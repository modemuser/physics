# Run 1797: the local-rate rule for two finite bodies (3 Dec)

**Searched first.** registry.py find "Brill Lindquist bare mass" (41 records; CRY-896, CRY-916 the own-mass 1/4 vs 1/2),
"local clock rate body ambient" (CRY-933 = run 1796), "interaction coefficient own mass"; seen.py "local clock rate source",
"total mass g00 ruler", "two bodies superposed stress". Nothing computes the local-rate rule for two finite bodies.
Definitions taken from notes/batch4/H098_BrillLindquist.md and notes/batch5/OwnMassForced.md: E_int = M_tot - (m1+m2)
= -k1 m1 m2/d + k2 m1 m2 (m1+m2)/d^2 + ..., BL: k1 = 1, k2 = 1/2; candidates: C2 m_i = a_i(1+a_j/2d) (ruler monopole),
C3 m_i = a_i (1+u_i)/(1-u_i) (clock-redshift mass), C8 (marking net) a_i = m_i(1 - a_j/2d) -> k2 = 1/4.

**Predictions (by hand, before the script).**
1. b1 = a1(1 - a2/d) + O(d^-2); exact solution of two linear equations. Test limit a1->0 gives b1 = a1 (1-U)/(1+U)
   with U = a2/(2d) after b2 = a2 (1 - 0)/(1+0) = a2: N_1 = (1 - a2/2d)/(1+a2/2d). OK.
2. Ruler total mass a1+a2; g00 mass (a1+a2+b1+b2)/2 = a1+a2 - a1 a2/d + ...: a mismatch at order a1 a2/d (the Newtonian
   binding energy), so the two masses will NOT agree. Coefficient: with C2 (ruler monopole m_i = a_i(1+a_j/2d)) and total
   a1+a2, k2 = 1/2 by identity (Brill-Lindquist's own algebra; ruler alone). With the clock-redshift definition
   m_i = b_i/N_i-type the local-rate rule makes b_i/N_i = a_i, so C3 and C2 coincide: I expect k2 = 1/2, not 1/4.
   With the g00 total mass as M_tot I expect k1 = 1/2 (half the binding) -- unsure.
3. G_00 = 0 for harmonic psi (chi harmonic too; G_00 depends on psi alone). G_0i = 0 (static). Midpoint G_ij: nonzero;
   I expect leading order unchanged at M1M2/d^4 only if b-a is O(1/d)... b - a = -a1 a2/d changes the cross terms at
   relative O(a/d), so I predict the leading M1 M2/d^4 stress is unchanged and the change enters at M1M2(M1+M2)/d^5.
   Flux of N psi^2 G_zz/(8 pi) stays Newton M1M2/d^2 at leading order.
4. Closure (i) agrees with the exact rule to O(1/d^2)-relative: b_i differ first at a_i a_j^2/d^2. Closure (ii) with
   b_i = a_i(1 - c/d): c = a1 a2/(a1+a2)*... to be solved; expect c depends on the ratio and so is not the same as local rule
   unless a1 = a2 (guess).

**Scripts.** run.py (closures, masses, Einstein tensor, flux), coeff.py (k1, k2 against the own masses; results_k.json).
Search of the code: Einstein tensor by the static reduction (R3 of a conformally flat metric, D_iD_jN); its normalisation
is checked against the Lean header: G_zz(midpoint, superposed) = 64 M1 M2/(d^2(d^2-(M1+M2)^2)) exactly (ratio 1), with a_i = M_i.

**Results (sympy exact unless marked).**
1. b1 = a1 (2d + a1 - a2)/(2d + a1 + a2), b2 = a2 (2d + a2 - a1)/(2d + a1 + a2). Series: b1 = a1 - a1a2/d + a1a2(a1+a2)/(2d^2) - ...
   Test limit a1 -> 0: b2 -> a2 and b1/a1 -> (1 - a2/2d)/(1 + a2/2d) = (1-U)/(1+U), U = a2/2d: run 1796's rule. b1+b2 = [2d(a1+a2) + (a1-a2)^2]/(2d+a1+a2).
2. Total masses: ruler a1+a2; g00: (a1+a2+b1+b2)/2 = (a1+a2) - 2a1a2/(2d + a1 + a2) exactly. They DISAGREE at O(1/d):
   -a1a2/d (the Newtonian binding energy, with a_i the amounts). Closure (ii) (g00 mass = ruler mass, b_i = a_i(1-c/d)) forces c = 0,
   i.e. the superposed rule b = a: no local rate with b_i < a_i can make the two masses agree.
   Interaction coefficient (E = M_tot - m1 - m2, expanded in the OWN masses m_i, as in H-098 / batch 5; coeff.py): the answer
   depends on the pair (own-mass definition, which total), so there is no single number:
   - ruler total, C2 own mass m_i = a_i(1+a_j/2d): k1 = 1, k2 = 1/2 (this is Brill-Lindquist; the ruler does not see b, so the
     local rate leaves it as it was).
   - own mass m_i = b_i/N_i = a_i (the body's clock amount divided by the local clock rate; this is what the local-rate rule says
     a body's own mass is), total from g00: k1 = 1, k2 = 1/2, and E_int = -m1m2/(d + (m1+m2)/2) exactly (a1,a2 are the m_i).
     BL's d^-3 term is -m1m2(m1^2+3m1m2+m2^2)/4, this one -m1m2(m1+m2)^2/4: they agree through 1/d^2, differ at 1/d^3 by m1^2 m2^2/4.
   - the marking-net definition a_i = m_i(1 - a_j/2d) (C8): k1 = 1, k2 = 1/4 with the ruler total (unchanged; 2 and 5/4 with g00 total).
     Marking at the clock count, b_i = m_i(1 - b_j/2d): k2 = 1/4 for every total.
   - C3 (clock-redshift mass, superposed lapse): k1 = 2, k2 = 3/2 with ruler total, as before.
3. G_00 = 0 and G_0i = 0 (G_00 checked at the midpoint and at a generic point; G_0i = 0 by hand for a static diagonal metric).
   Midpoint, coordinate components, exact: G_zz(local) = -96 a1a2/(d (d+A)(A... )) series 48 a1a2/d^4 [1 - (a1+a2)/(2d) + ...]
   (A = a1+a2); superposed: 64 a1a2/d^4 [1 + A^2/d^2 + ...]. G_xx = -G_zz/2 in both; off-diagonal 0.
   So the local rule DOES change the leading stress: 64 -> 48 (factor 3/4). Closure (i): 48 a1a2/d^4 - 28 a1a2 A/d^5: same leading, differs at next.
   Flux of sqrt(-g) G^z_z = N psi^6 G^z_z through the mid-plane, /(8 pi): superposed = a1a2/d^2 exactly (reproduces CRY-818, numeric 15
   digits at 4 points); local rule = a1a2/d^2 * 2d/(2d + a1 + a2) (digits, 15, three (a1,a2,d) points, matches that rational form to all
   digits shown; not proven). Newton at leading order, relative correction -A/(2d). (The weight N psi^6 is the one that calibrates
   the superposed case to exactly Newton; N psi^2 times the mixed component does not.)
4. Closure (i) b_i = a_i(1 - a_j/2d)/(1 + a_j/2d): b_i agrees with the exact local rule to O(1/d), differs first at -a_i^2 a_j/(2d^2) (series).
   Closure (ii): c = 0 (trivial; the superposed rule).

**Failed predictions.** (a) Prediction 3: I expected the leading stress M1M2/d^4 unchanged. Wrong: G is linear in (b - a) at leading
order, and b - a = -a1a2/d is the same order as the cross terms, so 64 -> 48. (b) Prediction 2 guessed the g00 mass would be
a1+a2-a1a2/d: right (exact -2a1a2/(2d+A)). (c) I expected k2 = 1/2 for the local rule "by identity"; that holds only with the
pair (own mass = a_i, total from g00) or (C2, ruler); other pairs give 1/4, 5/4, 3/2. (d) Closure (ii) was expected to give
a ratio-dependent c; it gives c = 0. (e) Prediction on the flux held at leading order, and the correction is -A/(2d).
**Slips.** First script versions used the wrong flux weight (N psi^2 times the orthonormal component) and a first reading of
k1, k2 in terms of a_i rather than the own masses m_i (BL then looks like k2 = 0); both corrected, the weight against CRY-818.
**Limits.** Midpoint only, not the field everywhere; flux closed form read from digits; BL formulas from memory
(m_i = a_i(1+a_j/2d), M = a1+a2), but the ruler-total/C2 row reproduces k1 = 1, k2 = 1/2 as the notes state, so the algebra is
consistent with them. The mass mismatch is for static point sources in this ansatz; not checked whether it is cured by a
different treatment of the bodies' own regions. Computed, not Lean. No claim that the framework is right or wrong.
