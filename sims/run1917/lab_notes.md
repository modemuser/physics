# Run 1917: does continuing W supply the hinge's map (Mercator)?

new: (a) one analytic function of n through nine: x = e^s, (n-2) s = Log R(x), R = -(x^3+x^2-1)/(x^3-x-1) (modulus 1 on |x|=1), so n(s) = 9 + 30 s^2 + (455/2) s^4 + ..., s = i theta (rotation, n<9) or s = eta (boost, n>9); the slope 30 is the Coxeter number of E8 / ticks a day. The angle-to-rapidity continuation is theta -> i eta, not Mercator.
new: (b) at E9 the level change per tick is exactly -<W^(t+1) alpha, theta> (240/240), counts E,Q per root over a day: six (E,Q) classes plus (0,30), ring-constant.
new: (c) E10 coefficient c_+ is linear in the E8 coordinates (generic functional in Q(rho)), NOT a function of (E,Q,f); only its day-average (W-fixed line Tvec) is s*f, exactly.
reproduced: det = 9-n, orders 12/18/30, Jordan block at 9, Lehmer rho = 1.17628081826 (CRY-1346, 1437); c_+ != 0 for all 240 (CRY-1436); level shift -f a day (CRY-1347/1348); T10 equals wordMat [0..9].

## Searched first
registry find coxeter series nine; find level bit stack; seen Lehmer. On file: CRY-1346 (Lean: det Cartan E_n = 9-n, definite to 8,
kernel delta at 9, signature (n-1,1) 10..12, turn of order 12/18/30, Jordan block at 9, real pair rho,1/rho above), CRY-1347
(genC/genS family y''+kappa y=0, kappa chosen by hand per regime; level shift n -> n - f a day), CRY-1348 (E9 real roots = E8 root x Z),
CRY-1436 (all 240 roots: E10 lift grows c_+ rho^t, c_+ != 0, bounded remainder), CRY-1437 (list statement n=6..12). THE-CORE.md: the
hinge map (sin theta = omega-alpha = tanh phi, N=e^{-2phi}). On file: the three regimes by sign of 9-n; c_+ nonzero. NOT on file (to my
search): c_+ as function of E9 counts; tau_n as one analytic function of n; Mercator partner of theta_n compared with eta_m.

## Predictions (written before running)
1. Coxeter poly of c_n = (x^{n-2}(x^3-x-1)+x^3+x^2-1)/(x-1). tau_n-2 is NOT linear in 9-n (only to first order, slope varies:
   theta^2/(9-n) at n=8 about 22, eta^2/(n-9) at n=10 about 40 or more). One analytic function: n(theta) from (n-2)theta = arg(-(x^3+x^2-1)/(x^3-x-1)) + 2 pi k, x=e^{i theta}, continuing to theta = i eta.
2. Mercator across nine: no exact match phi(theta_n) = k*eta_m for small integers; misfits of a few percent or more.
3. E9: bit values in {-2..2}; E+Q = 30; day sum of the level change = -f for all 240 roots (sign check); 28 roots with f=0.
   alpha = omega roots exist (E=Q=15) probably few or none.
4. E10: c_+ is LINEAR in the E8 coordinates of the root (lift is linear), so c_+(-a) = -c_+(a). It will NOT be proportional to f
   (f is also linear but with the integer vector C.Tvec; the E10 functional lives in Q(rho)). So c_+ will not be a function of f alone
   or of (E,Q): predicted failure of the "E10 reads the signed sum" idea.
5. Net: continuing W supplies the three regimes (sign of 9-n), the integer counts at E9, a rapidity ln(rho) per tick at E10;
   it does not supply the specific functions artanh/exp of the share.

## Results (out.txt, series_out.txt, e9_counts.json; run.py, series.py)
1. Char poly of c_n = (x^(n-2)(x^3-x-1)+x^3+x^2-1)/(x-1): verified n=3..16 symbolically. det = 9-n. Angles (smallest on the unit circle): n=3 2pi/3 (A2 x A1), 4: 2pi/5, 5: 2pi/8, 6: 2pi/12, 7: 2pi/18, 8: 2pi/30. n=9: (x-1)^2 (x+1)(x^2+x+1)(x^4+x^3+x^2+x+1) (Jordan block at 1 plus orders 2,3,5). Above: rho_n, eta_n = ln rho_n: n=10 1.176280818260 (0.162357612008), 11 1.230391434407 (0.207332358112), 12 1.261230961137 (0.232088197339), 13 1.280638156268, 14 1.293485953125, 15 1.302268805094, 16 1.308409006213. tau_n - 2 = -0.2679 (6), -0.1206 (7), -0.04370 (8), +0.02642 (10), +0.04314 (11), +0.05411 (12).
   Analytic family: with x = e^s, the polynomial's zero set is the curve (n-2)s = Log R(e^s); R has modulus 1 on the circle so n is real for s = i theta and for s real (checked: n(2pi/h_n) = n and n(eta_n) = n to 12 digits, n=4..16). Series (sympy, exact): n = 9 + 30 s^2 + (455/2) s^4 + ... So (tau_n - 2) = s^2 + s^4/12 ~ (n-9)/30: linear in 9-n only to first order; (9-n)/theta^2 = 22.80 at n=8, 16.41 at 7, 10.94 at 6; (n-9)/eta^2 = 37.94 at n=10. n(s) is even in s: so n<9 and n>9 are ONE function, rotation and boost being s -> i s. Not a polynomial family in n: the tau_n are algebraic numbers, each from E_n's Coxeter polynomial.
2. Mercator: phi_n = artanh(sin theta_n): n=8 0.210988, 7 0.356379, 6 0.549306, 5 0.881374 (n=3,4 near/over pi/2, not meaningful). Against eta_m (m=10..16) and multiples k/l, k,l <= 6: best misfits 0.14% (phi_8 vs 4/5 eta_15), 0.57% (phi_7 vs 4/3 eta_16), 2.2% (phi_6 vs 2 eta_16), 5% (phi_5 vs 4 eta_12). Nothing exact; the near ones are the usual small-denominator coincidences (and each uses a different m). The half-angle form gives the same numbers (identity). Through the analytic n(.): the Mercator partner of theta_8 is a rapidity at which n(eta) = 11.118 (not an integer); partners of eta_10..16 land at n(theta) = 8.342, 8.026, 7.848, 7.738, 7.667, 7.619, 7.585 (none integer). Reverse equivalents 2pi/theta: m=10 38.87, 11 30.52 (near 30 but not equal), 12 27.31. Failed prediction? No: predicted misfit; the 0.14% hit is the one to be wary of (a lead at most, no mechanism).
3. E9 exactly (Wf, turn9c in the tower order 3,1,2,4,0,5,6,7,8): level change on tick t = -<W^(t+1) alpha, theta> (240/240; one index later than the brief; sign minus). Day sum of the bit = f = pairD(Tvec, alpha) (240/240); the fixed line of W on E8 is Tvec, f(Tvec) = 30. Bits in {-2..2}. (E,Q,f,sum of squares): number of roots: (0,30,0,30) 2; (10,20,0,20) 6; (14,16,+-1,19) 30+30; (15,15,+-3,15) 20+20; (15,15,+-5,15) 6+6; (16,14,+-2,14) 30+30; (18,12,0,12) 20; (18,12,+-4,12) 15+15; (24,6,+-6,6) 5+5. E+Q = 30 always; (E,Q) constant on each of the 23 W-rings (ring lengths 2,3,3,5x6,6x2,10x4,15x6,30x2). Hinge values per class: sin theta=(Q-E)/30 = 1/15, 0, -1/5, 1/3, -3/5, -1/15 ...; N=E/Q: 7/8, 1, 3/2, 1/2, 4; phi: 0.066766, 0, -0.202733, 0.346574, -0.693147 (= -ln 2 for (24,6)); the (0,30) pair (ring length 2) has E=0: phi infinite (alpha = 0, a black wall). alpha = omega = 1/2 for 52 roots (the (15,15) class: 12 f=+-5, 40 f=+-3). The identity sin theta = tanh phi holds in each class (it is an identity of the shares, not of W).
4. E10 (Lean's T10, = wordMat [0..9] checked): c_+(alpha) = sum_i kappa_i alpha_i, linear in the root's E8 coordinates (lift is linear). kappa_i/kappa_0 are exact polynomials in rho (PSLQ, residual 1e-59): kappa_1/kappa_0 = rho + rho^3 + rho^5 - rho^8; kappa_2 = -1 + rho^2+rho^3+rho^4+rho^5+rho^6 - rho^8 - rho^9; kappa_3 = 1 - rho^3 - rho^5 - rho^6 - rho^7 + rho^8 + rho^9; kappa_4 = -1 + rho^3 + rho^7 - rho^9; kappa_5 = 1 - rho^3 - rho^4 - rho^5 + rho^9; kappa_6 = -1 + rho^5 + rho^6 - rho^9; kappa_7 = 1 - rho^2 - rho^3 - rho^6 + rho^9 (kappa_{4..7} fall by 1/rho each: eigenvector along the long arm). Compared to f (kappa vs C.Tvec = (-2,-3,-2,6,-1,-1,-1,-1)): ratios not constant. c_+ is NOT a function of f alone (for f=0 it ranges over +-6.01; for f=-1 over -4.33..6.54), NOT a function of (E,Q,f) (e.g. class (14,16,1): 30 roots, 30 different |c_+|, c_+ from -6.54 to 4.33; 120 distinct |c_+| over 240 roots = only alpha -> -alpha pairs coincide), correlation with f -0.17; f explains 2.9% of sum c_+^2. The exact relation that does hold: the mean of c_+ over a W-ring (= over a day) is s f, s = kappa(Tvec)/30 = kappa_0 (4+6rho+7rho^2+2rho^3+2rho^4-4rho^5-5rho^6-5rho^7+rho^8+rho^9)/30 (= -0.1717 in the norm u = max 1), checked on all 23 rings; this is linearity plus W^30 = 1 (c_+(P alpha), P the projection on the fixed line Tvec), not new. Oscillating remainder lives on the orders 2,3,5 modes of W. With the genuinely continued W_10 = tower order 3,1,2,4,0,5,6,7,8,9 (a conjugate of T10; same rho and char poly, checked), the picture is the same but f explains 63% (W_11 51%, W_12 46%); still no function of (E,Q,f); c_+ not constant on E9 rings. E11, E12: rho = 1.230391434407, 1.261230961137; same result (120 distinct |c_+|; ring-mean = s f with s = -0.6132, -0.5346 in the norm of W_n). Nothing at E10 is tanh or exp of the E9 share-height (a gap between classes: e.g. c_+ group ranges overlap across classes).
5. See the report below.

## Predictions scored
1 right (slope varies; 22.8 and 37.9 as guessed); the exact limit 30 and the series 9 + 30 s^2 + 455/2 s^4 were not predicted.
2 right (no exact match; misfits 0.14% to 5%).
3 mostly right: values -2..2, day shift -f, 28 roots f=0 all as predicted; wrong on indexing (shift by one tick: level change = -<W^(t+1) alpha, theta>) and on "alpha = omega roots few or none" (52 of 240, 22%); E=0 occurs for 2 roots (not predicted).
4 right: c_+ linear, not proportional to f, not a function of (E,Q). Not predicted: the exact day-average s f.

## Slips
- First Task 1 row for n=9 picked a spurious angle (2pi/5 is the nearest nonzero pair; at nine tau = 2 exactly). Ignore that row; n=3 smallest angle belongs to the A2 factor (A1 gives -1).
- PSLQ for E11, E12 with powers up to rho^(n-1) is vacuous (degree of rho is 10 or less there); no exact E11/E12 kappa relations stated.
- sed -i is blocked in this sandbox; edits done with python.

## Limits
Only the E8-lift [alpha,0,0] was tested at E10..E12 (one lift, two conjugates of the Coxeter element: T10 from Batch 23, and W_n in the tower order). Other conjugates give other kappa (c_+ depends on the conjugate), so 'c_+ is not a function of the counts' is shown for these two, not for all. Hinge map specifics are not claimed derived. E10+ iteration is mixed under the strict split; used as mathematics of the series only.
