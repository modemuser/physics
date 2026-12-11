# Run 1941: a body as 120 dots (four days, one after the other and all at once)

new: the whole 120-dot sequence of a body (four days, C4 between them), exactly: (a) the day-level part: for all 128 ladder roots the four day sums run round C4 as a cyclic sawtooth (always monotone up or down, 8 patterns x 16): climb F+3/2 a day, a period-4-day line of amplitude sqrt2 and a period-2-day line of amplitude 1/2 (in day-sum units); (b) ring 2 is present on alternate days only (amplitude 1/2, then 0) for all 32 matter orbits, ring 3 amplitude 2/3 or 0 (once 2/sqrt3), ring 5 amplitudes from a short list in Q(sqrt5); (c) the parallel path on the four null links: 0 of 240 roots is pure light; matter has exactly 3 space-like steps a day, always of type (-1,0,0,1); fixed (gauge) roots are time-like at every nonzero tick; (d) the 40 fixed roots S = 4g.
reproduced: ladder F, F+1, F+2, F+3 with T = 4F+6 (CRY-1515 as frames); 40 roots fixed by C4, 128 matter in 32 orbits of generations (4,3,2,1) or (-3,-2,-1,-4); class table of counts (CRY-1509); single frame on one link is null at every step (CRY-1520); the E12 form agrees with -2 e2 on 1200 steps.

## Searched first
`registry.py find square on the stack levels` and `find body 120 dots` (batch 25's turn of four steps the stack levels (0,0,0,1);
CRY-1512, 1515, 1520 reduce a body to four day sums f_i on four links; CRY-1556/1557/1558 the single-day waves, own time, quark doublets).
Not seen as a record: the whole 120-dot sequence of a body, the day-level Fourier part, the tick-by-tick parallel path on the four null links.
Name sims/run1941 was free (ls).

## Tested
For each root alpha, G = (bits(alpha), bits(C4 alpha), bits(C4^2 alpha), bits(C4^3 alpha)), C4 = s_theta s_8 s_7 (physics.tick).
1 counts over the body, old labels and tick's-frame classes of the four; 2 the day-level Fourier part (over days i) and the 120-point
spectrum; 3 ring amplitudes (2, 3, 5) of each frame, C4 as a phase/amplitude change, and the tick-by-tick sum S_t over the four frames;
4 own time E_body/120 and clock E_body/Q_body by kind; 5 the parallel path V_t = sum_i g_t(C4^i alpha) n_i on E12's four null links,
<V_t,V_t> = -2 e2_t, its kind each tick, path own time; 6 the paragraph. Exact: integers, Fractions, Q(sqrt5) by hand.

## Predicted (before running)
1. The 128 matter roots form 32 orbits of size 4 with one old kind and generations 1,2,3,4 (conjugates -k); 40 roots are fixed (gauge).
   In tick's-frame labels the four of an orbit are NOT one kind and E, Q change along the orbit (C4 does not preserve the classes of counts).
2. If the ladder F..F+3 runs in cyclic order along C4, the day-level part is climb F+3/2, a period-4 line of amplitude sqrt2 (|c_1| = sqrt2/2)
   and a period-2 line of amplitude 1/2. I do not expect the order to be monotone: expect it to be a permutation, giving other amplitudes.
3. C4 changes ring amplitudes (it does not commute with W); it is not a pure phase shift. The sum S_t = 4<W^t P alpha, theta> (P the projector on
   C4's fixed space) keeps fewer rings than a frame: purer. Fixed roots: S = 4g exactly.
4. Fixed roots: body = 4 x frame (E_body = 4E). Leptons and quarks differ in E_body/Q_body.
5. Fixed roots have V_t = g(n_1+..+n_4): <V,V> = -12 g^2, time-like at every nonzero tick, never null. Pure light (every step null or zero)
   expected for no root, or only a handful; most matter roots mix time-like, null and space-like steps.
6. A body adds to the rings 2,3,5 a ring of four days: lcm(2,3,5,4)=60 ticks per ring, 120 for the body's 120 dots.

## Results (run.py; output results.txt; all exact: integers, Fractions, Q(sqrt5); Parseval of the ring parts checked for all 240 days)
1. C4 orbits: 95; 40 roots fixed, 20 roots in orbits of size 2 (10 orbits), 180 in 45 orbits of size 4 (32 matter, 13 gauge-class). Old labels: all 32
matter orbits carry ONE kind with generations (4,3,2,1) or (-3,-2,-1,-4). Tick's-frame labels: 0 of 32 matter orbits have the four in one kind or one count class (12 kind patterns;
typically Q, d^c, L, u or ubar: a quark doublet, a lepton doublet and singlets mix); E varies along the orbit, e.g. e: classes (15,15)x2, (18,12), (24,6); nu: (14,16),(15,15),(16,14),(18,12).
Body counts (E_body,Q_body) by old kind (the same for kind and antikind): e (72,48) N=3/2; e^c (64,56) N=8/7; nu, nu^c (63,57) N=21/19; d (62,58) or (63,57); d^c (54,66) or (63,57);
u (62,58), (63,57), (72,48); u^c (54,66), (63,57), (64,56): leptons have one value each, quarks span three (one per colour orbit). Mean alpha_b over matter = 21/40 = the single frame's mean.
4 alpha_b omega_b: e 24/25, e^c 224/225, nu 399/400, d 899/900 or 399/400, d^c 99/100 or 399/400. Fixed roots: E_body = 4E exactly (all 40; kinds W 2, gluon 6, leptoquark 12, other triplet 20).
2. Day level: f_i = (F, F+1, F+2, F+3) always as a cyclic sawtooth; DFT over days: mean F+3/2, c_1 = (-1+i)/2 so a line of amplitude 2|c_1| = sqrt2 at 1 cycle per 4 days, c_2 = -1/2: a line of amplitude 1/2 at 1 cycle per 2 days
(the first printout of 'amp2=1' in an early draft was my factor 2; corrected). Per tick these are f/30, i.e. sqrt2/30 and 1/60. 120-point spectrum: only 58 percent of the power sits on bins k = 0 mod 4
(the within-day lines m/30), the rest is the day-to-day modulation: every ring line is amplitude-modulated by C4. Rings in the 120-sequence: 2 at k = 60, 3 at k = 40, 5 at k = 24 and 48 (of 120), plus sidebands.
Statement: the body's lines are the tick's rings (2,3,5) times the day-ladder (4 days): lcm(2,3,5) x 4 = 120 ticks; the new slow ring is a ring of FOUR DAYS with its own period-2-day harmonic.
3. Ring parts: C4 is not a phase shift on a ring. Ring 2: |S2|/30 = 1/2 on alternate days, 0 on the others (all 32 matter orbits): C4 switches ring 2 off and on. Ring 3: |S3|^2 over the four days sorted: (0,100,100,100) x16, (0,0,100,100) x12,
(100,100,100,300) x4 (amplitude 2|S3|/30 = 2/3 or 2/sqrt3). Ring 5 (|S5_1|^2 = p + q sqrt5): values 0, 36, 54+-18 sqrt5, 90+-18 sqrt5. The phase step day to day (turns): ring 3 mostly 1/6, ring 5 mostly 1/10, 3/20, 1/5, 3/10 (histograms in results.txt): not one constant.
Summed over the four frames tick by tick (S_t = 4<W^t P alpha, theta>, P the C4 average): ALL four rings (day sum, 2, 3, 5) survive for every matter orbit; the body wave is NOT purer (top-ring share 0.34 to 0.63 against 0.49 to 0.60 for single frames), and its mean square is 0.19 to 0.33 against 0.40 to 0.53: the frames partly cancel, none of the rings does.
4. Own time E_body/120 = alpha_b above. Pattern: leptons one value each, quarks three; a fixed (gauge) root is four equal frames, so alpha_b = alpha of its frame (gluon class 3/5 or 8/15).
5. Parallel path, <V_t,V_t> = -2 e2_t (the E12 form agrees, 1200 steps): over all 7200 steps: time-like 3596, null 1280, space-like 1020, zero 1304. Null steps are exactly the ticks with one active link, type (0,0,0,+-1). Pure light (every step null or zero): 0 of 240.
Matter (128): per day about 10 to 12 null, 3 space-like (always the pattern (-1,0,0,1), <V,V> = +2: never another space-like type), 12 to 16 time-like, 1 to 3 zero. Time-like norms -<V,V> in {2,6,12,18}: always 7 of norm 2 (the (+1,+1,0,0) pairs);
e.g. nu: {2:7, 6:5, 12:2, 18:1}, e: {2:7, 6:4, 12:1}, e^c: {2:7, 6:4, 12:3}. Path own time tau = sum sqrt(-<V,V>): nu 33.32, d 33.32, e 23.16, e^c 30.09, u^c 35.63 (mean per kind in results.txt); tau falls as E_body rises (e 72 -> 23.2, e^c 64 -> 30.1, nu 63 -> 33.3, d^c 60 -> 36.7): an observed order, not a law (tau/Q_body is not constant). 
Fixed (gauge) roots: all 40 time-like at every nonzero tick, -<V,V> = 12 g^2, never null or space-like. The 12 'room carrier' roots: no time-like step (24.7 space-like a day).

## Slips and failed predictions
- Prediction 2's second half failed: I expected the ladder's cyclic order along C4 not monotone; it is always a monotone cyclic sawtooth (8 patterns, 16 roots each).
- Prediction 3 failed: the summed body wave is not purer and no ring cancels; the day-sum plus all three rings survive.
- Prediction 4 right in form; 5 right (0 pure light, fixed time-like). Prediction 6 right as arithmetic (lcm 60 for 2,3,5 and 4 days: 120), but it is by construction: C4 has order 4.
- Slip: first draft doubled the amplitude of the period-2 line (fixed in code). Kind labels with minus signs duplicate the unsigned ones (conjugates give identical numbers); orbit counts above are over orbits, not doubled.

## Limits
- The 120-sequence restarts W's phase at each day (day i is bits of the root C4^i alpha, W^t from t = 0): this is how the days are defined here; no claim that it is the machine's own joining of days.
- 'Which link carries which generation' is a labelling: the norm is symmetric in the four links, so nothing here depends on it.
- tau is a path length of E12's form, a candidate for an own time; no mass or comparison with a measurement.
- Fourier lines of the 120-sequence are given exactly only for the day-level part and per-day ring amplitudes; the sidebands are listed by structure, the 120-bin amplitudes numerically (floats, share of power only).
- Not rechecked: batch 25's levels (0,0,0,1) of the stack; no Lean, no records written.
