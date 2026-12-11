# run2187: predictions (written before any computation; only run 2185, run 1803 and the records were read)

Question. Does the 16-component walk itself (run 1803's pair step W(q) = exp(-i m X) (V_L(q) + V_R(q)), CRY-947),
with nothing added but the binding K(r) -> 1/(pi r) (put in, as in run 2185), split the p level by spin, and with
which sign in way V (a phase per tick) and way S (m -> m - g K(r))?

Why model A was unreadable in 2185 (a reading of out_valleys.txt, to be tested): the positive-energy spin-1/2 octet
has, besides the w-type doublet (cos w = cos m prod cos q, at rest only at the Gamma class), a theta-type doublet
(cos 2 theta = prod cos 2q) whose rest points are the Gamma class, the X class (pi,0,0) and six (pi/2,pi/2,0)
classes. Near every one of these theta goes as |p| to first order, so every valley carries a hydrogen of the SAME
mass tan m: nine doublets' worth of 1s levels, mixed at short range by the kernel. That is the clutter of outA.txt.

Plan (how the valleys are separated, decided before computing):
 A1. The w-type doublet alone: the band whose shell is the walk's proven cos w = cos m prod cos q (CRY-617, CRY-947).
     It has no doubler (prod cos q = 1 only at the Gamma class). It is selected by its own analytic label, not by a
     fit. It is degenerate with the theta doublet on lines (where two sines vanish); a box with antiperiodic ends
     (q = pi (2n + 1)/L) has no grid point on those lines. Before using it I check that the w-band projector is
     continuous across those lines (if it is not, the w-band alone is not a smooth band and A1 is not clean).
 A2. The Gamma valley: w and theta doublets together, momenta within a cut of the Gamma class (the seven theta
     doubler valleys out). Shows what the theta partner at Gamma does to the levels.
 A3. The full step (all four bands, whole zone) once, at the largest box, to see whether the clutter is the valleys.

Predictions:
1. SYMMETRY. The 16 x 16 step has the cube's full group O_h as a symmetry D_R U(q) D_R^-1 = U(R q) for all 48 R
   (I put 60 per cent on it; the alternative is only the threefold turn about the body diagonal and parity, because of
   the fixed order of the thirds in V*). If O_h is there, the A1 levels are clean: s x2, p1/2 x2, p3/2 x4 by the
   double group's characters (G6, G6, G8), spread below 1e-9.
2. SIGN (the main question). The same as model B in both ways: V puts p1/2 below p3/2, S puts p3/2 below p1/2.
   Reason: at small q the w-band spinors are Dirac's with X in the place of beta, and the sign of the spin-orbit term
   comes from that algebra alone. Confidence: 80 per cent for V, 70 per cent for S.
3. SIZE. At weak coupling (a = 3, 4, m = pi/4) every level of A1 within 2 per cent of model B's (same shell, the
   overlaps <u(q)|u(q')> differ at order q^2), and the spin-orbit split within 30 per cent of model B's. At a = 2 the
   split may differ by a factor up to 2.
4. A2: each A1 level comes twice (w copy and theta copy), the two copies split by less than the p binding; the theta
   copy's p level splits by spin with the same sign. I do not know whether the two copies mix strongly.
5. A3: still unreadable at the largest box (levels x1 or scattered J^2), confirming the valleys as the cause.
6. CONVERGENCE. With two box sizes (64 and 96, or larger if memory allows) the a = 2 and a = 3 splits agree to 1e-3
   relative; a = 4 (p radius about 24 links) to a few 1e-3.
7. FILLING: the second s lies below the p levels in A1 in way S at all settings, as in model B (CRY-1974).
