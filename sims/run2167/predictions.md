# run2167: predictions (closed before run.py was written; 9 Dec 2026)

Searched first: `registry.py find` and `seen.py` on 'Casimir four adjoint', 'four-body invariant', 'closed walks
bracket', 'Pfaffian triality', 'quartic trace': one record (CRY-1898, which names this run's part 1 as its open
point), nothing else. On file and built on: CRY-1898 (pair Casimir on product states, by hand Omega = +2, 0, -12, -30,
-60 on two adjoints), CRY-1899 (no fifth as exchange), CRY-1900, CRY-1888 (two re-pairings add), CRY-1886, CRY-1890.

Normalisation, fixed here: invariant form with (theta, theta) = 2 (Killing form / 60); Frenkel and Kac's basis,
[e_a, e_b] = eps(a,b) e_(a+b), [e_a, e_-a] = -a, (e_a, e_-a) = -1. Omega = sum_k t_k (x) t^k - sum_a e_a (x) e_-a.
Tick's-frame labels for the nucleon roots; standard order.

## 1. The two-body Casimir on A adjoints
By hand, before computing: sum_(i<j) Omega_ij = (C_total - A C_adj)/2 with C(l) = <l, l + 2 rho>, C_adj = 60. On the
weight space mu the lowest value is at the irrep whose highest weight is the dominant image of mu:

    E_min(mu) = (|mu|^2 + 2 <mu_dom, rho> - 60 A) / 2.

- d, weight h (norm 2): -30 (the state is the bracket itself, sum N(a,b) e_a (x) e_b over all 56 pairs, not p (x) n).
- t, weight p + n + n' (norm 4, the 3875's weight): (96 - 180)/2 = -42.
- He-4, weight 2h (norm 8, the 27000's highest weight): (124 - 240)/2 = -58.
- So 1 : 1.4 : 1.933. PREDICTION: no state near 3.81 or 12.72. Stronger, by hand: |sum Omega_ij| <= 30 A on any
  weight (the trivial representation), so no state of three exceeds 3 deuterons and none of four exceeds 4: 12.72 is
  out of the operator's range altogether.
- A = 5 on 2h + r (norm 10, <r,h> = 0): (160 - 300)/2 = -70, i.e. 12 below four-plus-one (-58 + 0). PREDICTION: NO
  exact 'no fifth' from this operator: the fifth gains (12, against 16 for the fourth and 12 for the third).
- Inside D4 (C_adj = 12): weight 2h lowest (28 - 48)/2 = -10; a pair on weight h: -6. Dimension of the weight-2h
  space of four D4 adjoints: do not know (guess 1500 to 3000). The closed four's product state has mean 0 (CRY-1898);
  PREDICTION: it is not an eigenvector, and it has some weight on the lowest eigenvalue. How much: do not know.
- Compression to tensors of nucleon root vectors only (a 'nucleon-only' model): do not know; guess He-4/d between 2 and 4.

## 2. Closed walks through the place
Walks defined as moments of the hermitian step H_S = ad(sum over members (e_a - e_-a)) at the members' own states.
PREDICTION: W2 counts neighbours (links and exchange), ratios of order 1 : 2 : 2; with the place added the closed
four gains most (its four members all link to -h), but the ratio to d stays below 6; no ratio near 12.72.
Whether W4 shows a factor 2^2 for the closed four: do not know; guess: yes in one term, not in the total.

## 3. Invariants
- E8's invariants have degrees 2, 8, 12, ..: PREDICTION: the symmetrised four-trace and six-trace on the adjoint are
  exact multiples of products of Killing pairings for EVERY set of roots: the connected part is identically zero, on
  closed fours and all others. So 'non-zero exactly on closed fours' FAILS at degree four in E8.
- D4's adjoint: Tr_adj X^4 = (N - 8) Tr_v X^4 + 3 (Tr_v X^2)^2 at N = 8: also a pure product. The quartic
  invariants of D4 live in the three eights (v, s, c); differences of their four-traces are the Pfaffian-type
  invariants. PREDICTION: they are non-zero on the four-with-place terms (a, h - a, -b, -(h - b)) and
  (a, b, -(h-c), -(h-d)); values and signs: do not know. They cannot take the closed four alone (weight 2h is not 0).
- Degree eight, the first primitive degree of E8: the multilinear coefficient of the eight vectors e_a, e_-a (a in
  the four) in Tr(ad X^8). By hand for four ORTHOGONAL roots: it is 2520 x sum over roots charged under all four
  sl2 of (1/2)^4: non-zero (16 roots) when the half sum is a root, ZERO when it is not. PREDICTION: among orthogonal
  fours the eighth trace is non-zero exactly on closed fours; on non-orthogonal fours (D4, A4 classes) it is non-zero too.
- Tr(ad X^8) with a single root's value removed (I8 = Tr ad X^8 - c K^4, c fixed by I8(one root) = 0, a CHOICE):
  ratios d : t : He-4: do not know; guess not within 10 per cent of both measured ratios.

## 4. Table
PREDICTION: nothing hits both ratios within 5 per cent.
