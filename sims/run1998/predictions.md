# Run 1998: predictions, closed before any computation (7 Dec 2026 wave)

Question (the coordinator's identity, a hypothesis): at E_n (n >= 10) a root a = k+ u+ + k- u- + a_perp. Two numbers:
the invariant mu^2(a) = 2 k+ k- <u+, u-> = 2 - |a_perp|^2 (no turn changes it) and the rapidity y(a) = (1/2) ln|k+/k-|
(each turn adds ln lambda_n). H: mass ratios are e^(y_i - y_j). Storeys 12, 13, 14, 38; element c_n of run 1996 and its
four other orders (two at E38).

Searched first (registry.py find, seen.py): 'rapidity turn', 'light-cone root', 'k minus contracting', 'turns later
frame' (0 records, 0 lines each); 'rapidity' (60 records, all old map: BOD-002, BOD-003, BOD-069..072, BOT-133: rapidity
of two amounts on a line; none on the turn above E8); 'contracting eigenvector' (0; one line in run 1877's notes);
'boost invariant' (EIN-131, CRY-078: proper time -2 l f on two null links is the boost's invariant, Lean; CRY-1052).
Read: CRY-1705, 1734, 1741, 1744, 1755, 1759, 1760 and the notes of runs 1995, 1996, 1997. On file: k+ (CRY-1760,
CRY-1206, 1242, 1277). NOT on file: k-, mu^2, y for the roots; the state m turns later and its frame.

Normalisation (said before running): u+ and u- both have coordinate 1 on the link n_1 (run 1996). Then <u+,u-> is not
1 (it is -12.2 at E12), so I use mu^2 = 2 k+ k- <u+,u-> (free of the normalisation). y is fixed only up to one constant
for all roots at a storey; differences inside a storey are free of it.

## By hand, before running
- k-(a) = sigma(k+(a)), sigma the automorphism lambda -> 1/lambda of Q(lambda_n) (with the symmetric normalisation), so
  the formula of CRY-1760 holds at 1/lambda. Written as series: k+(a) = kappa sum_(t>=1) lambda^(-t) g_t(a) (the bits to
  come, discounted) and k-(a) = -sigma(kappa) sum_(s>=0) lambda^(-s) g_(-s)(a) (the bits behind, discounted).
- mu^2(a) = 2 <a, Pi_lambda a> lies in the real subfield Q(lambda + 1/lambda); it is (a constant) x B_a(lambda)
  B_a(1/lambda), i.e. a function of the autocorrelation of the day's thirty bits (cut at t = 1); on E8 it is a product
  of two linear forms <a, l><a, sigma l>.

## Predictions
1. k- linear with the bit polynomial at 1/lambda: yes (by hand). mu^2: order one, <= 2, both signs occur (I do not know
   the split). Not one value per kind, per generation or per place in either labelling (a product of two generic linear
   forms); I guess of order 60 to 120 distinct values on the 240 roots, none rational. A symmetry exchanging k+ and k-:
   I guess yes for c_n (a root map R with reversed bits, g_t(Ra) = +-g_(1-t)(a)), not sure it exists inside E8; for the
   other orders I do not know.
2. Older labels: differences between generations are not whole or simple numbers of turns (the carriers add); I expect
   |dy| below about 6 turns. Tick's labels: e^c exactly one turn per place (it follows from CRY-1760's ladder by sigma),
   the five e^c share ONE mu^2; the 20 steps of lambda^(n-3) are also exact in y. A few more exact whole steps may
   appear (ratio = lambda^r times a number of the real subfield): I guess a handful, not a rule. Storey against power for
   e^c: I do not know whether it is monotone; I guess the power is fixed by the position of the one bit in five, not by
   the storey in a simple way.
3. The state m turns later: I expect its E8 part to be W^m a only for m = 1 (c feeds a link and the link feeds E8
   back). Frame on the links: a lambda^m part k+ lambda^m (1, lambda, lambda^2, lambda^3), a lambda^(-m) part and a
   bounded quasi-periodic part (Salem conjugates on the unit circle; Phi_3 gives a period 3 at E12). m^2 of the link
   part GROWS as lambda^(2m) with coefficient 2 k+^2 sum_(i<j) lambda^(i+j) (u+ is null and its E8 part is not zero), so
   'mass grows along the turn' is a fact of the link part; ratios between two roots tend to (k+ ratio)^2, not to
   e^(2 dy); it is not mu^2 plus oscillation. With the E8 part put back through the day-sum frame: I expect the same
   growth, not sure of the sign.
4. H as a guide: I expect it to FAIL in every form listed: e^(dy) between generations is of order one to a few tens,
   depends on the colour for quarks (y is not colour-blind), and has no storey and order at which the three pairs of
   measured ratios (mu/e, tau/mu; c/u, t/c; s/d, b/s) come out together. Mirror reading (stated now): y of copy 1 read at
   E18, copy 2 at E25, copies 3 and 4 at E38, order c_n, the n_1 normalisation at each storey (a put-in: y across
   storeys is defined only by a normalisation). I do not know what it gives; I expect larger spreads but no match.
The tables of predicted ratios are written to out.txt by run.py BEFORE the measured values are read (section 4 prints
them in that order; the measured files are opened only after).
