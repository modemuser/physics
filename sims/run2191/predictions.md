# run2191: predictions (written before any computation; only run 2187, run 2185 and the records were read)

Question. Run 2187 bound the walk (16-component step, Gamma valley |q| < 1.1) and the control B (run 2185's
four-component step) to a fixed centre with the net's kernel K(r) -> 1/(pi r), in two ways separately:
V (a phase per tick) gives p1/2 below p3/2, S (the mass angle) gives p3/2 below p1/2; the split was a few per cent of
the p binding. Here both at once, as in the relativistic mean field of nuclei:

    H = P [ (w(q) - m) - g_s K(r) X + g_v K(r) ] P ,   g_v = r_v g_s ,   r_v in {0, 0.5, 0.8, 0.9}

(an attractive scalar in the mass angle and a repulsive vector as a phase per tick). Fixed depth (chosen here): the
1s centroid is held at the value it has at r_v = 0 with g_s = g_0 = pi/(a tan m), a = 2, m = pi/4 (2187's strongest
setting), in the same model, box and cut; g_s found by the secant method for each r_v.

Settings: qc = 1.1 as in 2187; model B (cheap) at L = 64 and 96 (128 if memory allows); the walk A4 at L = 48 and 64
(memory: under 1.5 GB a process). One setting (r_v = 0.8) also at qc = 0.8 and 1.4.

A remark made before running (by hand, a guide): with the free spinors of the no-pair projection the diagonal of the
binding is g_s <u|X|u> - g_v = g_s (M/E(q) - r_v) to leading order, so the net attraction falls with momentum and
vanishes where M/E = r_v (for M = tan m = 1, r_v = 0.9: |q| about 0.48, close to the 1s momentum 1/a = 0.5).
The off-diagonal spin-orbit part comes from <u(q)|X|u(q')> and <u(q)|u(q')> with opposite signs, so a repulsive
vector adds to an attractive scalar: proportional to g_s + g_v.

Predictions:
1. SIGN. p3/2 below p1/2 (the nuclear order) at every r_v, in B and A4, at every box and cut. 90 per cent.
2. STRENGTH NEEDED. g_s(r_v)/g_0 grows faster than 1/(1 - r_v) (the M/E effect): at r_v = 0.5 between 2.0 and 2.6,
   at r_v = 0.8 between 5 and 9, at r_v = 0.9 between 10 and 30; 30 per cent that the depth of a = 2 cannot be held at
   r_v = 0.9 at all (then I state it and drop to the depth of a = 3 for that row).
3. Q1, SIZE. At fixed 1s depth the p split grows roughly like (g_s + g_v)/g_0, i.e. by factors near 3, 9, 19 (or
   more, by prediction 2) at r_v = 0.5, 0.8, 0.9 over r_v = 0. Relative to the spacing between the n = 2 and n = 3
   shells (the kernel is 1/r, so the shells are hydrogen's), the split goes from about 0.13 (r_v = 0) to between 0.5
   and 3 at r_v = 0.9: comparable to the spacing, as the brief guesses. The d split grows with it, smaller than the p
   split at the same r_v (d states sit further out).
4. Q2, GAPS. The kernel is Coulomb-shaped, so without a large split the gaps fall at 2, 10, 28 (per kind, 2j + 1 a
   level, the hydrogen shells n^2 x 2), not at 2, 8, 20; a gap at 28 there is hydrogen's n = 3 closure, not
   Mayer and Jensen's f7/2. With the split near the shell spacing (r_v = 0.8, 0.9) the p1/2 rises toward the n = 3 shell
   and 3d5/2 falls toward the n = 2 shell: I expect the largest gaps to move to 2 and 8 (1s; 2s + 2p3/2), with the
   next gap not at 20. The box (L = 64 at a = 2) does not hold n = 4, so 4f7/2 is not seen and an f-made 28 cannot be
   tested. 60 per cent for "2 and 8 are the largest gaps at r_v = 0.9".
5. WALK vs CONTROL. A4's splits within 10 per cent of B's at the same cut (2187: 3 to 10 per cent), for every r_v;
   A4's counts are B's doubled (the second spin 1/2, CRY-1979).
6. BOX. n <= 2 levels to 1e-3 relative between L = 64 and 96 (B); n = 3 levels move by a few per cent.
7. CUT. The split at r_v = 0.8 changes by tens of per cent between qc = 0.8 and 1.4 (the vector part's spin-orbit comes
   from short range, 2187 section 6.3); the sign does not change.
