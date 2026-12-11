# Run 1803: a massive walker with both hands in three dimensions ("an electron moving")

## Searched first
`registry.py find` ("massive walker three dimensions packet", "mass shell both hands", ...) and `seen.py` ("tick16 pair step 3D", "massive packet velocity"): many hits on the 16-component pair (CRY-617, 620, 623, 726, 734: mass shell, T1, Dirac algebra; run 1660/1684 for 1D along a cube axis; CRY-644 meeting along Higgs roots). No hit for a 3D real-space packet of the pair step. Folder name sims/run1803 was free.

## What is tested and why
The pair step W(k) = exp(-i m X) diag(V_L(k), V_R(k)) (X = swap(T1), V_R the mirror, the 8-link combined step V*) in full 3D: unitarity, the proven shell cos w = cos m cos phi_j(k) at 24^3 momenta, band census, then Gaussian packets on the positive-energy spin-1/2 bands moving along a cube axis, body diagonal and a generic direction. First step of "take an electron, embed it in space-time, make it move and watch it move".

## Predictions (written before the packet runs)
(The T1 relation T1 V_L T1^T = V_R^-1 was probed at three off-axis momenta before these were written: it held to 1e-15. Not a prediction, a slip of order.)
1. W unitary to 1e-15; shell holds on all 16 bands at all momenta to <1e-12 (CRY-617 did 1e-15 on spot momenta).
2. Census at generic k: 4 positive + 4 negative energy spin-1/2 states (two doublets: w-type, theta-type, degenerate at k=0 and on cube axes), 4 flat states (E=+-m, +-(pi-m)) and 4 heavy states near pi - theta.
3. Light speed (m=0) is 1 grid hop a tick = 1/2 cube side a tick, exactly along an axis, isotropic at small k.
4. Packet centre-of-mass velocity equals the packet-averaged group velocity of the shell to better than 1e-3 relative for the fast and middle cases; the slow m=0.1 case is the worst, because the packet's momentum width (1/sigma ~ 0.12) is wider than k0.
5. Hand split: f_L = (1 + <Z>)/2 with <Z> = +-v/c (textbook (1 +- v/c)/2) at low speed; at speed 0.9 the lattice will bring a visible deviation. My guess (a guide, not a result) is the exact form <Z> = sin(phi)/sin(omega).
6. Real-space 3D evolution (N=64) agrees with the exact k-space evolution to ~1e-12.

## What was built
`lib03.py`: the 16-component pair step in k-space, exact, per momentum: W(q) = exp(-i m X) diag(V_L(q), V_R(q)), reusing sims/run1660/lib1659 (VL, VR, T1, X = swapW(T1), S8, Rev, quaternion matrices) unchanged; q = site momentum, k = 2q, N^3 periodic grid, hop = 1 grid unit = 1/2 cube side. The right walker is V_R = the same step with right quaternion multiplication; T1 V_L T1^T = V_R^-1 holds off axis to 1e-15 (so the "mirror" is NOT ambiguous off the axis; no choice was needed). Real space: `check.py`/`realcheck.py` apply the hops explicitly in 3D. `packet.py`: bands, packets, exact moments. `run.py`: 18 cases. `viz.py`: PNG and HTML.

## Checks (check.json, realcheck.json)
- Unitary: max |W^dagger W - 1| = 1.8e-15 (24^3 momenta, m = 0.1, 0.3, 1.0, offset grid and a grid containing the axes and k = 0).
- Mass shell cos w = cos m cos phi_j(q) on all 16 bands at all 13824 momenta: largest deviation 2.7e-15 (phi_j from the eigenphases of V_L, 8 of them, each giving +-w_j); also with the analytic labels phi_j in {0, pi, +-phi_w, +-theta, +-(pi - theta)}, cos phi_w = prod cos q_a, cos 2 theta = prod cos 2q_a: 2.4e-15.
- Real-space 3D explicit-hop pair step against the k-space W on a random N=8 state: 4.5e-16. Packet N=64, 30 ticks real-space against exact k-space evolution: 4.4e-15 relative, norm conserved to 1e-15.
- Along a cube axis against lib60/lib84: real-space 1D chain `build_U` (N=24, m=0.3) eigenphases against the union of my k-space eigenphases at q = 2 pi j/24: 6.2e-15.
- Hostile note: this verifies the formula given the eigenvalues of V_L; that every eigenvector of W is one of U + U^T is not tested separately (the eigenphases are, so the shell holds as a spectrum).

## Band census (m = 0.3; generic q, off the axis)
16 = 2 flat at E = +-m (one each sign; k-independent), 2 flat at +-(pi - m), 8 spin-one-half states (4 of positive energy, 4 negative: two doublets, one with cos w = cos m prod cos q ("w type"), one with cos 2 theta = prod cos 2q ("theta type")), 4 heavy states at pi minus the theta-type energy (2 + 2). The two doublets coincide on every cube axis (4-fold) and split only at fourth order off axis. At rest (q = 0): 5 states at +m (4 spin-1/2 + 1 flat spin-0) and 5 at -m, 3 each at +-(pi - m). So the octet of spin-1/2 is two Dirac fermions' worth (each 2 spins x particle/antiparticle), not one; a "massive electron" band is chosen as the positive-energy part of this octet (4 states), the packet is on the union; its w-type weight is 0.58 to 0.93 (printed per case). No band is light-like with m > 0; the flat bands do not disperse at all.

## Packets (results_cases.json, 18 cases; N = 96, density std 8 grid units, helicity +1/2 reference at k0)
Speeds are group speeds of the shell at k0 as a fraction of c = 1 grid hop per tick = 1/2 cube side per tick (massless limit speed along each direction is 1.0 at small k, checked numerically). Moments (centre of mass, width) are exact k-space moments, not the box centre of the real-space density (the circular mean fails once a slow packet is wider than N/4: my first pass gave 0.32 instead of 0.074 for the slow case and was a slip of the method, not of the walk).

| m | dir | k0 group speed | packet-mean speed (law averaged over packet) | measured | rel. dev. | width start -> end (grid) |
|---|---|---|---|---|---|---|
| 0.1 | axis | 0.1 | 0.0739 | 0.0740 | 4e-4 | 9.4 -> 48.7 (120 ticks) |
| 0.1 | axis | 0.5 | 0.3814 | 0.3814 | 1e-4 | 9.1 -> 23.0 |
| 0.1 | axis | 0.9 | 0.8210 | 0.8212 | 2e-4 | 8.2 -> 9.1 |
| 0.3 | axis | 0.1 / 0.5 / 0.9 | 0.0978 / 0.4692 / 0.8887 | same to 1e-4 | 6e-4 / 1e-4 / 5e-5 | 8.5->23.8, 8.2->11.6, 8.0->8.0 |
| 0.3 | diag | 0.1 / 0.5 / 0.74 | 0.0979 / 0.4700 / 0.7177 | 0.0980 / 0.4705 / 0.7186 | 6e-4 / 9e-4 / 1.2e-3 | 8.5->23.8, 8.2->11.4, 8.1->8.4 |
| 0.3 | generic | 0.1 / 0.5 / 0.756 | 0.0979 / 0.4701 / 0.7350 | 0.0980 / 0.4705 / 0.7357 | 7e-4 / 9e-4 / 9e-4 | similar |
| 0.1 | diag, generic | 0.1 / 0.5 / 0.9 | 0.074 / 0.382 / 0.826 | agree to 6e-4 / 8e-4 | | |

All 18 are in results_cases.json. Norm conserved to 2e-16 (k-space evolution; the real-space real check above agrees with it). The residual 1e-4 to 1e-3 between the measured centre-of-mass speed and the packet-averaged group velocity is largest off axis, where the two doublets split; I read it as the interband part of the velocity (not tested separately).

Speed: the massive w-type band cannot reach 0.9 c along the body diagonal or the generic direction at m = 0.3: its largest group speed is 0.822 (diagonal) and 0.840 (generic) c, against 0.955 on an axis and 0.995 (m = 0.1, axis); lattice dispersion bends the massive band's speed down. Those two cases were run at 0.9 of that maximum instead (0.74, 0.756 c). Limiting speed along an axis: 1 grid hop per tick = 1/2 cube side a tick exactly (m = 0); nominal speeds of the packet are below the k0 values because packets are broad in k (width 1/8 = 0.125 against k0 as small as 0.01).

Energy: omega (shell) against sqrt(m^2 + |q0|^2): m=0.1, |q0| = 0.058: 0.11553 vs 0.11558; m = 0.3, |q0| = 0.18: 0.34823 vs 0.34963 (0.4%); m = 0.3, v = 0.9 on the axis (|q0| = 0.69): 0.745 vs 0.755 (1.3%). The packet mean energy is higher than omega(k0) for slow packets because of the broad momentum distribution (0.146 vs 0.1005 at m = 0.1 v = 0.1). Group speed against p/E (continuum): at v_g = 0.9, m = 0.3 axis: p/E = 0.918 vs lattice 0.900.

Hand: left share of the norm at k0 is f_L = (1 + <Z>)/2 with <Z> = -v_g(k0) for helicity +1/2 and +v_g for -1/2, on a cube axis to 1e-9 and off axis to 3e-3 (helicity there is itself only 0.49 to 0.5: k.J does not commute with the step off axis). So f_L = (1 -+ v/c)/2 with v the lattice group speed, the textbook form with the lattice's v (not with p/E: that differs, 0.918 against 0.900 at v = 0.9 m = 0.3). At rest 1/2; at 0.1, 0.5, 0.9: 0.45, 0.25, 0.05 (packet values: 0.449, 0.257, 0.051 for m = 0.3 axis; the packet's mean differs from k0 value since it is a mean over momenta). The left share stays constant in time (to 4 digits) in the positive-energy octet. Which hand is "left" is the block of V_L; positive helicity carries mostly the R block in this convention.

## Failed predictions and slips
- Prediction 5: <Z> = sin(phi)/sin(omega) FAILED: it is cos m times too large; the exact form found is <Z> = -v_g (= cos m sin(phi)/sin(omega) on an axis where dphi/dq = 1; checked, 0.9421 x cos 0.3 = 0.9000).
- Prediction 4 (1e-3 relative for fast and middle cases): met (1e-4 to 1.2e-3); also met for slow cases once the moments were taken in k-space (first attempt with the box circular mean: failed by a factor 4, wrapping).
- Prediction 2 only partly: the band count of the spin-1/2 octet I predicted as two doublets: found; flat counts 2 + 2: found; heavy 4: found.
- Speeds of 0.9 are not reachable at m = 0.3 off axis (see above): not predicted.
- T1 relation probed before predictions were written (noted above).
- The "q = 0" grid point (5-fold degenerate, incl. a spin-0 flat band) is dropped from packets; its weight is ~1e-4.

## Limits
- "Electron" here: a left walker (V*) and a right walker (its mirror) joined by a free mass angle m through X = swap(T1): 16 components, no E8 label. The only thing from E8 is the pairing e_L with e^c of spine/what-a-mass-keeps.md; the dynamics does not use it. No charge, no field, no gauge link: a free particle. Spin is on the octet; the packet is on the union of two doublets that are degenerate at rest.
- Put in: the pair of hands, T1, the mass angle m, the combined step V*, N, the packet width and helicity reference. The packet lives on the positive-energy band by construction (no antiparticle, no flat band, no heavy band weight); zitterbewegung therefore absent by construction.
- Slow packets (v = 0.1 c) spread to 24 to 49 grid units in 120 ticks and move only 1.1 to 1.5 packet widths; "several widths" is met only for v >= 0.5 (3 to 4 widths). N = 96 box: pictures of slow cases are wrapped-sensitive; the table values are exact moments.
- The real-space density circular-mean centre agrees with the k-space centre to 0.00 to 0.05 grid when the packet is narrow (see realspace_vs_kspace_com_maxdev) and not for slow wide packets.
- Computed (floating point), not Lean. Helicity eigenstates are exact only on cube axes.
- Zero use of external data; nothing published.

## Files
check.json, realcheck.json, results_cases.json, results.json, frames.npz (projected density and slices), frames_slow_diag_m0.3.png, frames_fast_diag_m0.3.png (top row a z-slice through the packet, bottom the z-projection, four times), electron.html (2.2 MB, three cases, 60 frames each; opens locally). No matplotlib in the .venv: PNGs written with a plain zlib writer.
