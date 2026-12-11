# Run 1996: predictions, closed before any computation

Question: is the generation carried by the growing (Salem) part of the Coxeter element of E_n, n = 10..14 (38 if cheap)?

Element used: c_n = the tick W in the standard order (4,2,3,5,1,6,7,8,0) followed by s_10 .. s_n ("tick then the link reflections"); this IS a Coxeter
element of E_n in the standard order extended up the chain, so the two descriptions asked for are one element. All Coxeter elements of E_n are conjugate
(tree diagram), but not by maps that keep E8, so the E8 form may depend on the order: four other orders are run beside it.

Already on file (searched: 'Salem', 'stretch generation', 'spectral radius', 'expanding eigenvector', 'hierarchy growth', 'generating function bits lambda'):
CRY-552, CRY-330, CRY-1170, CRY-1211, CRY-891, CRY-1753 (the polynomials and lambda_n); CRY-1206, CRY-1242, CRY-1277 (u+ null, link part a geometric run,
c_+ non-zero on all 240 roots, not a function of f); CRY-295 (the stretch splits the four copies 1+1+1+1, does not separate quarks from leptons, by sign
counts and means, bipartite cut, n = 10..13); CRY-1462. 'stretch generation' and 'hierarchy growth': nothing.
NOT found on file: the form l written in the labels; a closed formula for k+ from the thirty bits; seat-to-seat ratios as powers of lambda; the triangle.

## Predictions

1. Reproduced: characteristic polynomials and lambda_n of CRY-552/CRY-1753; u+ and u- null; link part a geometric run (CRY-1206). No surprise expected.

2. k+ is a linear form for a trivial reason: c is an isometry, so the left eigenform for lambda is <., u->, k+(a) = <a, u-> / <u+, u->, and since E8 is
   orthogonal to the links, l = (E8 part of u-) / <u+, u->, in E8 tensor Q(lambda_n). I expect l to be generic: all eight components non-zero, so it
   DOES contain the generation forms c6, c7, c8, with weights of the same order as the charge weights. I expect it to tell a lepton from a down quark on a
   single leg (any generic linear form does) and not on the sum of the legs.
   A formula I expect (by hand, before running): c(a) = W a + g_1(a) (one link), k+(c a) = lambda k+(a), W^30 = 1, so
   k+(a) = kappa / (lambda^30 - 1) * sum_(t=1..30) lambda^(30-t) g_t(a), i.e. l = kappa (lambda W - 1)^(-1) theta: the day's thirty bits read as a
   polynomial in lambda. To be tested exactly in Q(lambda).

3. Older labels: the seats differ by adding a fixed root (the carrier), so k+ of seat j = k+ of seat 1 + <carrier_j, l>: an ADDITIVE shift, the same
   for all 16 states. So I predict the seat-to-seat ratios depend on the state, are of order one, and are NOT powers of lambda.
   Tick's labels: the place is moved by W^6, and k+(W^6 a) = lambda^6 k+(a) - kappa sum_(t=1..6) lambda^(6-t) g_t(a). So an exact factor lambda^6
   between neighbouring places needs six empty ticks in a row. I do not know how many states have that; I guess few or none, and that the ratios around the
   ring of five are of order one (below lambda^6) for most states, with signs changing. A full geometric ladder around the ring is impossible
   (lambda^30 k+ = k+ would force k+ = 0). Honest: this is the one place where I think a hierarchy could show, and I do not know the answer.

4. Additive: k+(a) + k+(b) = -k+(h). Lepton and down share h (CRY-1755), so the sums of the legs are equal and the difference
   k+(a_L) - k+(a_D) = -(k+(b_L) - k+(b_D)) = <a_L - a_D, l>, non-zero. Nothing beyond CRY-1755's statement for any linear form is expected.

5. Guide only: I expect no storey at which all six measured log-ratios are whole numbers of turns within errors; with six numbers and five storeys a
   near-whole value or two by chance is likely. I do not know.

My own expectation overall: the growing part is a linear form on E8, so on roots it can only add; a hierarchy needs the seats to be related by the turn
itself (W), which is the tick's labelling, not the older one.
