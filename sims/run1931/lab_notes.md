# Run 1931: the slope is the unit (the level's rate as a pure number; omega = v^2 + ripple energy; two readings of the signed slope)

new: (1) the unsigned and signed slopes of the level, u_c = (Q-E)/30 and v = f/30, with the ripple energy r = mean g^2 - v^2 per class and kind, and its split by ring
(steady v^2, period 2, 3, 5); the zigzag (runs of rest and motion, reversals) per class; the proper time of the zigzag path against the chord; R1 (velocity) against R2 (own time)
side by side. NEW relative to CRY-1556 / run 1930 (Fourier amplitudes, Parseval per root, the level as a height with a free constant kappa: here no constant is used at all),
CRY-1508/1509/1510 (counts, classes, u = omega - alpha: here v = f/30 and the identity omega = v^2 + r), CRY-1512 (the level delta is one of the four null links).
reproduced: the 240 bit sequences (physics.tick); classes (E,Q) of CRY-1509; Parseval per root of run 1930 (mean g^2 = f^2/900 + ring energies); mean square 1/2 (CRY-1208).

## Searched first
`registry.py find zigzag checkerboard`: 11 records; the old map's MAT-091 (Feynman's checkerboard, 'mass as how often a zigzag flips', put in by hand, old map, run 1302) is the one relative:
there a latch phase sets the flip chance; here the zigzag is the day's bit sequence itself. `registry.py find own time links forward back`: 524 loose hits; CRY-078 (Lean
tower_proper_time: on E12's null links the interval of l n_1 + f n_2 is -2 l f, own time tau = c sqrt(l f)) is the one used. Nothing on file for 'omega = v^2 + ripple energy'.

## Predicted (before running)
P1. omega = Q/30 equals v^2 + r (r = the ripple energy = mean g^2 - v^2, i.e. Parseval) on the 180 roots whose bits all have size <= 1, and FAILS on the 60 roots of class (14,16) (the quarks),
each of which has one bit of size 2: there Q = sum g^2 - 3, so omega = v^2 + r - 1/10. (The identity is Parseval with r defined as the rest: no content in itself beyond Q = sum g^2.)
P2. r is rational on every root (Q/30 - f^2/900): W 1, gluons 2/3, |f| = 2: 416/900, |f| = 3: 441/900 = (7/10)^2, |f| = 4: 344/900, |f| = 5: 425/900, |f| = 6: 144/900 = (2/5)^2, singlets 2/5;
quarks 479/900 with Q, 569/900 with sum g^2. sqrt(r) rational only for W, |f| = 3, |f| = 6. No sqrt5 anywhere in r (the golden parts of the two fives cancel in their sum).
P3. Zigzag under R1: the proper time along the path, sum over ticks of sqrt(1 - u_t^2), is E (rest ticks) per day = alpha, exactly, and never exceeds the chord sqrt(900 - f^2) (reverse triangle);
the quarks' size-2 tick is a step of speed 2: superluminal under R1.
P4. R2 d tau/dt = |f|/30 agrees with nothing: not with N = E/Q, not with sqrt(1-v^2), not with alpha, and is 0 for all 28 roots with f = 0 (including the W that never rests).
P5. u_c is not a function of v alone beyond the class table (the f = 0 roots split three ways); no simple closed rule Q(|f|) (16,14,15,12,15,6): I expect none except via r.
P6. No readout in the bits alone decides R1 against R2: the two differ on the same root (gluons: path time 1/3 against 0).

## Results (run.py, out.txt; exact Fractions; not Lean). Parseval with ring energies is exact on all 240 roots (periods 1, 2, 3, 5 only).
Table (class by (|f|, E, Q); v = f/30; r = mean g^2 - v^2 = the ripple energy; rings = (period 2, 3, 5) parts of r; kinds are tick's-frame labels, old labels differ and are in out.txt):
- W x2 (0,30): v=0, omega=1, r=1 (ring 2), alpha=0, sqrt r = 1. Gluons x6 (10,20): v=0, omega=2/3, r=2/3 (ring 3), alpha=1/3. Singlets x20 (18,12), f=0: omega=r=2/5 (ring 5), alpha=3/5.
- |f|=1 quarks x60 (14,16): v^2=1/900, r=569/900 (with sum g^2; identity fails, below), omega=8/15, alpha=7/15. |f|=2 d^c x60 (16,14): v^2=1/225, r=104/225, omega=7/15, alpha=8/15.
- |f|=3 L x40 (15,15): v^2=1/100, r=49/100 (= 0.7^2), omega=alpha=1/2. |f|=4 u^c x30 (18,12): v^2=4/225, r=86/225, omega=2/5, alpha=3/5.
- |f|=5 X x12 (15,15): v^2=1/36, r=17/36, omega=alpha=1/2. |f|=6 e^c x10 (24,6): v^2=1/25, r=4/25 (= 0.4^2), omega=1/5, alpha=4/5.
- IDENTITY: omega = v^2 + r holds exactly on 180 of 240 roots; on the 60 quarks (class (14,16): each has exactly one bit of size 2) omega = v^2 + r - 1/10 (30 sum g^2 = 19, Q = 16). Parseval is the cause: r is defined as
  the rest, so the identity is Q = sum g^2 (every nonzero bit of size 1) and nothing more. alpha = 1 - v^2 - r < 1 - v^2 on every root (r > 0 always: no root is purely steady); time dilation squared 1 - v^2 is 0.9994 to 0.96, alpha is 0 to 0.8.
- r is rational on all classes (no sqrt5: the golden parts of the two fives cancel in their sum), r*900 = 900, 600, 360, 569, 416, 441, 344, 425, 144. sqrt r rational only for W (1), L (7/10), e^c (2/5). Distinct r (nine values, singlets and u^c share 2/5 vs 86/225:
  the singlets' 2/5 is NOT the u^c's 86/225; sorted): 4/25 < 86/225 < 2/5 < 104/225 < 17/36 < 49/100 < 569/900 < 2/3 < 1; mass^2 ratios all rational, listed in out.txt (e.g. e^c : W = 4/25).
  The order of the 'masses' sqrt r: e^c 0.40, u^c 0.62, singlet 0.63, d^c 0.68, X 0.69, L 0.70, Q 0.80, gluon 0.82, W 1.00; there is no hierarchy (all within a factor 2.5), no generations: r is a class property, a count.
- Ring split of r (30 r in each ring, exact): ring 2: 15/2 when present (Q, L, X) or 30 for W; ring 3: 20/3 when present or 20 (gluons); ring 5: 24/5 (equal golden parts: Q, u^c, e^c) or 36/5 (d^c, L) or 12 (singlets). So Q = f^2/30 + sum of the present rings' parts (+3 for the quark's size 2):
  the class is a function of |f| because the SUPPORT (which rings are present) is, not because of an arithmetic rule in |f|. Check |f|=2: 2/15 + 20/3 + 36/5 = 14. No other closed rule found (16, 14, 15, 12, 15, 6).
- Straightness |f|/Q = 1/16, 1/7, 1/5, 1/3, 1/3, 1 for |f| = 1..6 (quark: |f|/S = 1/17 with the two-step). Only e^c (|f|=6) is straight (reversals 0, one step in five): CONFIRMED. W, gluons, singlets alternate sign at every nonzero bit (reversals = Q): pure zigzag.
- The shape of the zigzag is not a function of the class: the same (E,Q,|f|) comes with different numbers of rest-runs (|f|=3: 9 and 3; |f|=2: 8 and 6; singlets 6 and 12), reversals equal.
- R1 (velocity): proper time of the zigzag PATH per day = sum over ticks of sqrt(1 - g^2) = E exactly (a rest tick contributes 1, a light-speed tick 0) = 30 alpha. Chord (the day's straight interval) sqrt(900 - f^2) = 30 sqrt(1 - v^2). path/chord = 0, 1/3, 0.6, 0.467, 0.534, 0.50, 0.605, 0.507, 0.817
  (W, gluon, singlet, then |f| = 1..6): always < 1 (reverse triangle). So under R1 alpha is the proper time of the zigzag: alpha = E/30. The clock rate N = alpha/omega is then (proper time of the path)/(light-speed time of the path): the ratio rest ticks to moving ticks.
  The 60 quarks' bit of size 2 is a step of speed 2: spacelike (interval 1 - 4 = -3): not a null link. Rapidity artanh(f/30) and Doppler^2 (30-f)/(30+f), gamma are in out.txt (gamma = 1.0006 to 1.021).
- R2 (own time): d tau/dt = |f|/30 = 1/30, 1/15, 1/10, 2/15, 1/6, 1/5 agrees with N, alpha, sqrt(1-v^2), omega in no class; and 0 for the 28 f=0 roots incl. the W, which under R1 are at light speed on every tick.
- <u^2> = mean g^2: clock (1 - <u^2>)/<u^2> and ruler (2<u^2>)^2 equal N and (2 omega)^2 on 180 roots; on the quarks they would be 11/19 and 361/225 against 7/8 and 256/225. So the dictionary row 'ruler 4 omega^2' needs <u^2> = omega = Q/30 (bits of size <= 1).

## Predictions against results
P1 confirmed (identity on 180, fails by exactly 1/10 on 60; one bit of size 2 each). P2 confirmed in every value (569/900, 104/225 = 416/900, 49/100, 86/225, 17/36, 4/25 ...; sqrt rational exactly for W, L, e^c).
P3 confirmed (path tau = E; superluminal tick on the quarks). P4 confirmed. P5: confirmed that no rule in |f| alone; found the rule via support (above), which I had not predicted in that form.
P6 confirmed: the readings differ already on the gluons (path time 1/3 against R2's 0).
Failed or slipped: none in numbers. A wording slip in the brief: 'the 180 roots without a bit of size 2' came out right; 'omega = v^2 + r as E^2 = p^2 + m^2' defines m^2 = omega - v^2 for ANY omega, v, so 'mass' is a rename of the remainder (see below).

## Limits
Exact, but not Lean; kinds from physics.labels. r, 'mass' and 'velocity' are readings of Parseval and of the level's slope. Tick, not E12: the level is a coordinate on E9's stack; that it is a null direction of E12 is CRY-1512 (the level delta is one of the four null links), used as given. No quarks' size-2 step has a place in R1 (speed 2). The mean g^2 = omega for 180 roots is a count identity; whether omega or mean g^2 is the physical 'unsigned share' on the quarks is not decided here (both listed). 'R2' follows CRY-078 for E12's own time (forward minus back); on the stack, signed level is a net not a pair of links, so R2 is applied by analogy only. Does 'the slope is the unit' leave a constant free: see report.
