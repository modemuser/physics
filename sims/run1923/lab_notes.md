# Run 1923: the observer's angle against the family phase 2/9, tested on the charged leptons' own counts (machine side, exact where rational)

## new:
Relative to CRY-1509 (classes of counts), CRY-703/706 (2/9 as a share product, never a phase) and CRY-677 (phase = free frame momentum): the leptons' own counts tested as a phase per family step. (Files: run.py -> out.txt; run2.py -> out2.txt; exact Fractions for rationals, floats 1e-12 for asin/atanh.)
1. Exact 2/9 at a lepton class, one: class (18,12) (e and e^c of reading-B copy 3, f = +-4): (1/3) x (omega/alpha) = (1/3)(2/3) = 2/9, i.e. level shift 1/3 per family step (CRY-679 pitch/3) times 1/N, the inverse clock. 2 of 2976 scale trials; it is the only lepton class where omega/alpha = 2/3; it is NOT the electron's own copy (copy 1 is (24,6)), and it shifts with the copy (copies 1,2,4: no hit), so it is no constant phase.
2. Exact 2/9 as a pooled count: in reading B copy 1 the pair e + e^c (classes (24,6) + (16,14), f = 6 and -2) has E = 40, Q = 20 over 60 ticks: shares 2/3 and 1/3, alpha*omega = 2/9, mean height u = -1/3, and u_e + u_ec = -3/5 - 1/15 = -2/3 = 3 x (-2/9). The other copies pool to 1/4, 6/25, 1/4. But: this is a sum of two roots' counts (the roots are orthogonal, their sum has norm 4, not a root), the same 40:20 pooling occurs for u copy 4 with u^c (so it is not tied to leptons), and 600 of the 28680 root pairs pool to E = 40 (2.1 percent).
3. Reading A: every lepton root is in one class by kind ((15,15) for all L, (24,6) for all five e^c): no copy-to-copy change of counts, so nothing for a family step to shift; all 60 + 60 + 30 inner products of L(Q=-1), L(Q=0), e^c with the six roots of (10,20) are 0 (the leptons lie in the six's centraliser E6, as the colour singlets they are).
4. Exact hits of 2/9 in all of (b) by class: 6 at (10,20) (alpha*omega itself, 4 alpha*omega/4, omega/3 with shift 1/3...) and 2 at (18,12); none at (15,15), (24,6), (16,14), (14,16). The gluon A2 remains the only class with alpha*omega = 2/9 (6 of 240 roots, CRY-1509 reproduced).
5. Pair (L(15,15), e^c(24,6)) in reading A: phi_L - phi_R = ln 2 (checked to 2e-16), theta_L - theta_R = asin(3/5) = 0.643501, N_R/N_L = 4, alpha_L omega_R = 1/10, alpha_R omega_L = 2/5, aw_L aw_R = 1/25, aw_R - aw_L = -9/100. Of 38688 pair combinations (ops + - * /, scales 1, 1/3, 3, targets 2/9, 2/3, 1/3, sqrt2) the only 2/9 hits are those of 1 and 2 above; the A pair yields only 1/3 and 2/3 (aw N type, trivial: 1/4 x 4 = 1 etc.), no 2/9, no sqrt2.
6. Frame totals, reading B, 120 ticks: e: E = 72, Q = 48 (3/5, 2/5, aw = 6/25); e^c: E = 64, Q = 56 (8/15, 7/15, aw = 56/225); 90 ticks (copies 1-3): e 57/33, e^c 49/41. Reading A: the frame is 4 x the day: (60,60) and (96,24). No 1/3, 2/3 at frame level. The carriers c_12 = alpha_7, c_23 = alpha_8, c_34 = -theta are all in class (14,16), f = -1 each (the copies differ by one: reproduced CRY-1468), aw = 56/225 each; together 42:48 of 90. The six are joined to B electrons: e copies 2 and 3 and e^c copies 1, 3, 4 have inner products -1,-1,0,0,1,1 with the six (so joined by a root), e copies 1, 4 and e^c copy 2 are orthogonal; the carriers likewise -1,-1,0,0,1,1.
7. Koide ratios (guide): delta = 2/9 gives 206.7703 and 16.8180 (reproduces CRY-703). The nearest other candidates are one third of a lepton height: asin(3/5)/3 = 0.2145 (e, class (24,6)): 138.6 and 17.47 (-33 percent, +3.9 percent); ln 2/3 = 0.2310: 359.8 and 16.11 (+74 percent, -4.2 percent). Everything else is far (the (18,12) heights 0.2014, 0.2027: 79 to 83 and 18.5; aw = 0.24: 752 and 15.4). No candidate other than 2/9 itself gives both ratios within 1 percent. Day angle E*Q/30 (BOT-126 accumulated): 7.5, 4.8, 7.2 for (15,15), (24,6), (18,12); mod 2 pi/3: 1.217, 0.611, 0.917; none is 2/9 or 2 pi/3 - 2/9 = 1.872.

## reproduced:
Run 1917/1918 (E, Q, sq) for all 240 roots (0 mismatches); <alpha,b> = signed bit sum for all 240; the classes and sizes; the lepton classes per copy (CRY-1509/run 1918): e (24,6), (15,15), (18,12), (15,15), e^c (16,14), (15,15), (18,12), (15,15) with f = 6,5,4,3 and -2,-3,-4,-5 (CRY-1468: copies differ by one); reading A leptons L (15,15), e^c (24,6); CRY-703 Koide ratios for 2/9.

## Results (summary; details in out.txt, out2.txt)
See `new:` above. Per-copy theta of the electron e: -0.6435, 0, -0.2014, 0; per-copy differences 0.6435, -0.2014, +0.2014: none a constant per family step (they differ, one even sign), so a phase 'level shift x angle per level' is not the same on each step in reading B; (aw) differences 9/100, -1/100, 1/100, never 2/9. The sums of theta, phi over copies 1-3: -0.8449, -0.8959 (e), -0.2681, -0.2695 (e^c): not 2/3.

## Predictions: hit and miss
1. WRONG in part: one exact lepton hit (class (18,12), (1/3)(omega/alpha)); right that it is at an odd place (copy 3 only) and that the six gluons are the only class with aw = 2/9.
2. Right: 1/4, 4/25, 6/25, 56/225 (nearest 0.2489 and 0.24, none 2/9).
3. Right: ln2/3 = 0.2310 and asin(3/5)/3 = 0.2145 are near and do not give the ratios (74 and 33 percent off in mu/e).
4. Half wrong: e frame totals 3/5, 2/5 right; but 'no sum anywhere gives 1/3, 2/3' fails: pooled e + e^c of copy 1 is 40:20 (and u copy 4 with u^c, so not lepton-specific).
5. Right in B (joined by +-1); in A the lepton roots are all orthogonal to the six (not predicted).
6. Net prediction holds: no exact 2/9 tied to the charged leptons as a phase: the two hits are a class coincidence of one copy and a pooled sum of two roots' counts.

## Slips and limits
- 'lambda' was not defined in the brief; I used ln N = -2 phi. The candidate list is mine; 2976 + 38688 combinations scanned, so a 2/9 from small rationals is cheap; a hit counts only with a mechanism, and neither has one (the 1/N weighting of a level shift has no derivation; pooling counts of two orthogonal roots is not an operation of the machine on file).
- Scale lists (shifts 1, 1/3, -1/3, -1; times 1, 1/30, 4, 4/30, 30, 120, 1/4, 1/120) were chosen before the run but are not exhaustive.
- Reading A per-place (generation) classes taken from run 1918: all places equal; the ring's place order and any seat-dependent count were not examined.
- Only the standard order of the nine reflections (STD). Koide numbers are guides.
- The 'mod 2 pi/3' test allows +-2/9; the Koide ratio is invariant under delta -> -delta and delta -> delta + 2 pi/3.

## Searched first
`registry.py find` / `seen.py` not run by this job (no git/Lean/network; read-only on the registry): read in full the dossier `notes/two-ninths-dossier.md`, and records CRY-664, 674, 677, 679, 703, 706, 254, 1468, 1470, 1508, 1509, 1510, 1512, BOT-126, BOT-167, BOT-180 straight from `registry/results/*.jsonl`. On file: CRY-677 (the phase is a free momentum along the frame), CRY-703 and CRY-706 (2/9 = product of shares per family step, never a phase in radians; no area, holonomy or flux tried gives 2/9 rad), CRY-1509 (class table; 2/9 occurs on exactly 6 roots of 240, the gluon A2 in reading A), BOT-167/BOT-180 (shares 1/3, 2/3 of a node; 80/160 split). NOT on file: the leptons' own counts turned into a candidate phase per family step, and the pair (L, e^c) as the natural lepton quantity.
Setup copied from run 1918 (roots, W, counts E, Q, day sum f, labels via sims/batch9/lib_batch9.py: RB = old labels (reading B), RA = tick's frame (reading A)). Run: `.venv/bin/python sims/run1923/run.py` -> out.txt.

## Candidates, named BEFORE computing their values
Quantities x for a class (E,Q), alpha = E/30, omega = Q/30 (exact Fractions): alpha*omega, 2 alpha*omega, 4 alpha*omega, u = omega - alpha, N = alpha/omega, 1/N, alpha, omega (exact); theta = asin u, phi = atanh u, lambda = ln N = -2 phi (my reading of 'lambda'), theta/2pi (floats; they can equal 2/9 only if the class is irrational-free by accident, so compared to 1e-12).
Scale factors per family step: level shift L in {1 (CRY-1468), 1/3 (CRY-679 pitch +1 a round of three steps), -1/3, -1 (copy 4 pitch)} times time scale T in {1, 1/30 (per tick), 4 (per frame of four), 4/30, 30, 120, 1/4, 1/120}. delta = L*T*x. Tested: equal to 2/9 exactly (rationals), or equal to +-2/9 mod 2pi/3 within 1e-12 (floats). The number of trials is printed so a hit can be weighed against the number of tries.
(b) per class: (15,15), (24,6), (18,12), (16,14), (14,16), and reading B per-copy e and e^c classes.
(c) pairs: for every ordered pair of the basic quantities of two classes, sum, difference, product, ratio: equal to 2/9, 2/3, 1/3, sqrt2 (1e-12).
(d) shares 1/3, 2/3: per-root classes, sums of E and Q over the 4 copies (120 ticks), over copies 1-3 (90 ticks), over carriers c_12 = alpha_7, c_23 = alpha_8, c_34 = -theta; inner products of the six roots of class (10,20) with the lepton roots in both readings.
(e) frame totals E_frame, Q_frame of e, e^c over copies 1..4 in B; in A all five places have equal counts so the frame total is 4 x the day.
Koide ratios for every delta that is within the range of the guide or an exact hit: sqrt(m_n) ~ 1 + sqrt2 cos(delta + 2 pi n/3); ratios against 206.768 and 16.8177 (guide only).

## Predictions (written before the run)
1. No exact 2/9 appears for any quantity of a charged lepton's class ((15,15), (24,6), (18,12), (16,14)) at a natural scale (L, T) from the list: the exact 2/9 exists only for class (10,20), the six gluons of reading A (CRY-1509). Any lepton hit I find will be at an odd scale, with several trials.
2. alpha*omega of the lepton classes: 1/4, 4/25, 6/25, 56/225; the nearest is 6/25 = 0.24 and 56/225 = 0.2489, none 2/9 = 0.2222.
3. The pair (L, e^c) in reading A: phi_L - phi_R = ln 2, theta_L - theta_R = asin(3/5) (= 0.6435); one third of these, ln2/3 = 0.2310 and asin(3/5)/3 = 0.2145, are near 2/9 (4% and 3.5%) but neither is 2/9, and neither gives mu/e within 1e-3 of the guide.
4. Frame totals of e in reading B come out as 3/5, 2/5 of 120 ticks, not 1/3, 2/3. No lepton root sums to a third and two thirds anywhere in (d).
5. The six (10,20) roots are joined to some lepton roots by inner product +-1 (they are not orthogonal to all of them), but this does not make the lepton quantity 2/9.
6. Net: no exact 2/9 is tied to the charged leptons; I expect to say so.
