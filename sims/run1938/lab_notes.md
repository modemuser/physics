# Run 1938: a dot is a meeting of two chi (machine side, exact)

new: against CRY-1508/1509/1556/1558 (the dot with theta, root by root): a dot of ANY two roots is a meeting; closed forms for the signed sum (F = f f') and for the sum of squares by period; the 14 x 14 meeting table; day means of every label (only hypercharge is steady, exactly); meeting shares of matter with gluon, W and X roots; self-meeting by ring length.
reproduced: classes of counts (CRY-1508), periods 2, 3, 5 only (CRY-1556), f = -6Y and the kinds (CRY-1509), orbit lengths of W, the 60 roots (CRY-1558) as the ring-30 and ring-15 kinds.

## Searched first
`registry.py find meeting two chi rate`, `seen.py meeting chi dot`: 486 lines in the notes and papers mention meeting/chi/dot. On file: QUA-089 and QUA-096 (adopted: a mark needs a meeting; a reading is where two meet; the far places only turn), the overview.tex adoption of 23 Nov (a reading is a count of meetings between two tables), CRY-1508 (counts of every root), CRY-1509 (who sits in each class), CRY-1556 (bits = steady part + ripples of period 2, 3, 5), CRY-1557, CRY-1558 (60 roots ARE theta once a day), CRY-1202/1204 (forces from a source on the four links; like repels for odd rank). Not found on file: the dot <W^t a, theta> read as the meeting of two roots, and the pair statement M_t(a, b) for any two roots; so this is the first record for it.

## Tested
M_t(a, b) = <W^t a, b> for all 240 x 240 ordered pairs, t = 0..29; counts of M = 0, +-1, +-2; signed sum; unsigned share; exact Parseval by period (Ramanujan sums); labels' day means via the label vectors; meeting shares with carrier roots; self-meeting.
Guide, not result: our bet that alpha is a rate of meetings showing through the wall.

## Predicted (before running)
1. The task's formula "signed sum = f f'/30" is the MEAN; the sum is f(a) f(b), because W on E8 has a one-line fixed space (charpoly (x-1)(x+1)Phi_3 Phi_5 from the package: only periods 1, 2, 3, 5) and b_beta = f(beta) b. Prediction: F = f f' exactly on all 57600 pairs; the day mean is f f'/30.
2. The mean unsigned share is 19/40 for EVERY fixed beta (not theta only): W permutes the roots and each root has 114 of 240 roots with nonzero dot. Per class of beta the mean over alpha is 19/40 too; the structure is in the pair, not the average.
3. sum_t M_t^2 = (f f')^2/30 + E_2 + E_3 + E_5, nothing else (periods 1, 2, 3, 5 only), for every pair. E_3 = 15 |P_3 a|^2 |P_3 b|^2 and E_5 = 15 (|P_5a|^2|P_5b|^2-type sum over the two planes) depend on amplitudes only; phase differences set when the meetings fall, not how many.
4. Day means of labels: only tick's-frame hypercharge is steady (its vector is -b/6 so <b,l>/... gives Y itself); T3 and colour of the tick's frame ripple with zero steady part. Old labels: not predicted (possibly nonzero steady parts for old T3 and Y).
5. Self-meeting: W roots: 2, -2, 2, ... (ring of 2, M = -2 at t = 1); gluons 2, -1, -1 (ring 3); sum of the day = f^2.
6. Candidates: expect 1/30, 1/15, 1/3, 2/9 among the shares; 19/40 only as the all-pair mean.

## Results
All files: run.py, out.txt (full tables), results.json. Exact: integers and Fractions on all 240 x 240 x 30; period-5 split in complex floats (errors 1e-14), flagged.

1. A dot of two roots takes only -2, -1, 0, 1, 2 (counts over (t,a,b): 7200, 403200, 907200, 403200, 7200); g_t(a) = M_t(a, theta) reproduced. So the dot is a meeting of two chi, exactly.
2. Signed sum F(a,b) = f(a) f(b) on all 57600 pairs (= 36 Y Y' in the tick's frame); day mean f f'/30. Like and unlike: net plus for same sign of Y, net minus for opposite; zero if either is a gluon, a W or a singlet (f = 0). f per kind: Q -1, d^c -2, L 3, u^c 4, X +-5, e^c -6 (conjugates the opposite), W, gluon, nu^c 0.
3. Unsigned share: the mean is 19/40 for EVERY beta and every alpha (each root has 114 of 240 roots with non-zero dot), not for theta only. For beta = theta the share by class of alpha is Q/30: 1, 2/3, 8/15, 1/2, 7/15, 2/5, 1/5. The 14 x 14 kind table is constant (min = max) on 171 of 196 entries; rows all average 19/40. Highlights: Q x gluon 2/3, Q x W 1, W x W (+ and -): |M| = 2 every tick; gluon x gluon 1; nu^c meets only Q-type, u^c, d^c, e^c at 2/5..7/10 and none of W, X, gluon.
4. Parseval: sum_t M^2 = (f f')^2/30 + 30 n2 n2' + 15 n3 n3' + E5 exactly on all pairs (W on E8 has characteristic polynomial (x-1)(x+1)Phi3 Phi5: periods 1, 2, 3, 5 only). n_d(a) = |P_d a|^2, sum_d n_d = 2, n1 = f^2/30. E5 = 15 (m1 m1' + m2 m2') over the two period-5 planes. Because each plane is one complex line, |h_k(a,b)|^2 = h_k(a,a) h_k(b,b): the ENERGY of a meeting depends on amplitudes only; the phase difference (arg h_k) fixes when in the day. The ripple weights by class: (0,30): n2=2; (10,20): n3=2; (14,16): (1/30,1/2,2/3,4/5); (24,6): (6/5,0,0,4/5); (18,12) splits into (0,0,0,2) and (8/15,0,2/3,4/5).
5. Labels (vectors l, label = <a,l>, checked on all roots): steady part over a day = f(a) <b,l>/30. Tick's frame: <b,l> = -5 for Y and Q, 0 for T3, the three colour weights and the five c' (generation) vectors: ONLY hypercharge is steady, and exactly (b is fixed by W, so <W^t a, b> = f(a) every tick). The electric charge in the tick's frame ripples with period 2 only, and only on the doublets (Q, Qbar, L, Lbar), the X and the W (T3 flips with the clock of two); it is constant on u^c, d^c, e^c, their conjugates, singlets and gluons. Old labels: every label has a non-zero steady part (T3 -f/20, Y -f/12, Q -2f/15, colour -f/15) and ripples of period 3 and 5 on the quarks and 5 on the leptons: only the tick's-frame labels separate 'steady' from 'ripple'.
6. Carriers (tick's frame): meeting share with the six gluon roots: 2/3 for every quark and conjugate (and X), 0 for leptons; with the two W roots: 1 for doublets (Q, L and conjugates, X), 0 for singlets; with X: Q, L 1/2, u^c 2/3, d^c 1/3, e^c 1. Strong : weak for Q = 2/3 : 1 (u^c, d^c: 2/3 : 0). The photon vector q (not a root): share of ticks with non-zero charge: 1 on quarks and e^c and W, 1/2 on L, 0 on nu^c and gluons; mean square of Q-label: Q 5/18, u^c 4/9, d^c 1/9, L 1/2, e^c 1. Numbers 1/30 (as n1 of the doublet quarks), 1/15 and 3/8 do not appear as shares; 2/9 appears only as the mean square of the OLD charge on gluons (and as alpha omega of their shares 1/3, 2/3: the value is the old-label charge's, a lead only). 19/40 is the all-pair mean, nothing more.
7. Self-meeting: ring length: W 2 (M = 2, -2, ...; opposite self at t = 1, the only roots with W^t a = -a), gluon 3 (2, -1, -1), nu^c 5, e^c 5 (2, 1, 1, 1, 1), X 6, L 10, u^c/d^c 15, Q 30 (one self-return a day); orbits 15: 90, 30: 60, 10: 40, 5: 30, 6: 12, 3: 6, 2: 2. Day sum of M_t(a,a) = f^2: 0 for W, gluon, nu^c; 1 Q; 4 d^c; 9 L; 16 u^c; 25 X; 36 e^c.


## Slips
- Failed: the task's 'signed sum = f f'/30' (and its form with 30/<b,b>): that is the MEAN; the sum is f f'. Predicted correctly beforehand.
- Failed: '19/40 for theta only': it is the mean for every beta.
- Failed: the guessed candidates 1/30, 1/15, 3/8 as shares: not found. 2/9 only as an old-label mean square on gluons.
- Predicted and right: only hypercharge steady in the tick's frame; periods 1, 2, 3, 5 only; self-meeting patterns. Old-label steady parts were not predicted (all non-zero).
- Printing: the first class table used slashes inside fractions; reprinted with ';'. One crash (numpy int in a Fraction), fixed.

## Limits
Machine side only: no space, no coupling constant is derived; the shares are counts of ticks of a root with a root, not yet a rate that a wall shows. The reading 'alpha is a rate of meetings' is a guide (our bet), not a result; nothing here fixes alpha_em. 'Share with W/gluon roots' uses the tick's-frame names (a naming); period-5 plane split is in floats. Not Lean.
