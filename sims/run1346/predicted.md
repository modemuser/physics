# run 1346: what is E10? Predictions (saved before the first run, 28 Nov)

Searched first: `registry.py find E10 hyperbolic`, `find E9 affine frames`, `seen.py E10`, `seen.py negative direction Lorentzian`:
CRY-035 (the question), BOT-118 (hit on "hyperbolic" only), tower runs 692-693 (E10 as rank 10, ticks in eights and fours;
data, not redone). Nothing on the form of E10 itself, no count of its roots.

Tested: the ten-node form (E8 in the tower's order, closing node on node 8, tenth node on the closing node), its roots by
mirrors, its vectors by direct enumeration, and how fast the reachable roots grow per mirror step, against E8 and E9.

Coordinates used: C10 coordinates (nodes 1..8, closing a0, tenth a_-1), and lattice coordinates (x in E8, a, b) with the basis
alpha_1..alpha_8, delta, g = -(delta + alpha_-1). Level l = coefficient of the tenth node = -b. Frame a = coefficient of delta.
Norm(x, a, b) = x.E8.x + 2ab.

Predictions (by reasoning from textbook facts, not yet run):
1. det C10 = -1. Basis change has determinant +-1 and gives E8 + [[0,1],[1,0]].
2. delta = (2,3,4,6,5,4,3,2,1,0) has norm 0; delta + alpha_-1 has norm 0; 2 delta + alpha_-1 has norm -2.
   No vector of negative norm at level 0. The smallest negative norm is -2.
3. Roots (norm 2) by level l and frame a: number of E8 vectors of norm 2(1 + l a) = 240 sigma_3(1 + l a) when 1 + l a >= 1,
   1 when 1 + l a = 0, none below. So level 0: 240 in every frame. Level 1: frames -1, 0, 1, 2: 1, 240, 2160, 6720.
   Level 2: frames 0, 1, 2: 240, 6720, 240*sigma_3(5)=30240. Level 3: frames 0, 1: 240, 17520.
4. Norm 0 at level l >= 1, frame a: 240 sigma_3(l a) (a >= 1), 1 for a = 0 (the vector -l g). At level 0 only the multiples of delta.
   Norm -2: needs l a >= 1; the first is level 1 frame 1 (1 vector: 2 delta + alpha_-1).
5. Mirror closure from the simple roots reaches every norm-2 vector in the window (positive real roots by height are exact).
6. Branching, ball of k mirror steps from the 240 roots of frame 0 (and also from one simple root):
   E8: flat at 240. E9: grows linearly (fitted power about 1, between 1 and 2). E10: exponential; late ratio near the growth rate of
   the Coxeter group of E10 (textbook: Lehmer's number, about 1.176). For k = 1..6 the ratios will still be larger and noisy (above 1.3 early).
7. Failure modes I expect: the early ratios of E10 are not yet a constant; the E9 power may come out between 1 and 2 at small k.
