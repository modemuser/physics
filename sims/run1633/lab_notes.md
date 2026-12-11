# run1633: what is a count? amounts (scattered, signed) vs counts (never negative) on the E12 net

## Searched first
registry.py find (counts amounts squares share; angle delivers amounts), seen.py (angle delivers amounts). Read: run1631 (chain, residue), run1616 (two counts on two null links;
a1,a2 type-blind harmonic, sum uniform => u harmonic, ruler L=(2 omega)^2 is a SQUARE of the harmonic 2 omega), run1628 (walk on M, cos w = (1/4) sum cos p_i, p_i = k.s_i - nu),
Lean TopDown/Rule/SquaresForced (a wire's share is its square: the budget kept by the event is sum of squares), TopDown/Rule/Bottom (corners, lines).

## Predictions (written BEFORE running)
A. Squares of link amounts at a static solution: rho = sum psi_l^2 is NOT harmonic (lap rho ~ |grad p|^2 > 0 at second order in the gradient); the time-part share of the
   all-ones direction alpha_1 = p^2/(8 rho) is 1 - O(grad^2). A time/space share split of the eigenvector of the moving walk will NOT give 4 alpha omega = (dt/dtau)^2 for the all-ones split
   (at rest e_+ = (1+xyz)/sqrt2 gives 1/2,1/2). The split that works is forward/backward: Hellmann-Feynman gives dw/dnu = alpha_T - omega_T exactly (T = +1 forward, -1 backward).
B. Classical shadow T = squares of S8: 9/16 reversal, 1/16 each of 7 others. Static (lambda = 1) stationary flows: n obeys mean-value EXACTLY (Fourier: 3N = (2C+1)N). Link counts
   f(x,b) = n(x+b)/12 + n(x)/24 >= 0. In time: 2 lam^2 - C lam - 1 = 0 (diffusive, D = 1/24 per axis, cube side 1), NOT lam + 1/lam = 2C.
C. = the HF result: rest alpha=1, light alpha=omega=1/2; clock alpha/omega -> infinity at rest, so the picture is the opposite of the old one (old: flat space alpha=omega=1/2).
D (new). Positive uniform amounts are an exact eigenvector (S8 1 = 1): positive static amounts p are fine for the all-ones direction; negativity only lives in the transverse parts.
   Two species of amount (ticks, bits), type-blind linear walk, sum uniform: both harmonic, >= 0 near the uniform background.

## Results (run.py -> results.json; numerics with residuals, algebra by hand where stated; nothing is Lean, nothing registered)
Convention: 8 links = corners sigma/2, forward = product +1 (T=+1), backward T=-1; U = Pi D S8, phase exp(i(k.d - nu T)); cos w = (1/4) sum cos p_i confirmed (max err 1e-15 over 50 random (k,nu)).
A. (i) Every eigenvector of the quadratic factor has |P_ones psi|^2 = 1/2 exactly (s1 = 0.5 to 1e-16 in all 9 table rows, rest and light): the all-ones "time-part" share of the amounts is 1/2
   always, so alpha_1 = omega_1 = 1/2: no information, NOT 4 alpha omega = (dt/dtau)^2. (Proof not written; numerical.)
   (ii) Hellmann-Feynman (by hand, checked 2e-10): dw/dnu = <T> = alpha_T - omega_T (forward share minus backward share of the eigenvector). Hence 4 alpha_T omega_T = 1 - (dw/dnu)^2 EXACTLY.
   Rest: alpha_T = 1, omega_T = 0 (eigenvector = all four forward links); light (nu=0): alpha_T = omega_T = 1/2 (dw/dnu = S/sin w -> 0).
   (iii) STATIC: a nonconstant p cannot belong to a stationary state: (U psi = psi at x and at x+d_l gives p(x) = p(x+d_l)). At complex k with C(k)=1 (harmonic p) the eigenvalue 1
   has a 3-dim eigenspace, all with p = 0, and a JORDAN BLOCK (ranks of (U-1)^n: 5,4,3). So psi(t) = psi_0 + t psi_1, |psi_1|/p = |k|/4 (0.025 at |k|=0.1, 0.205 at 0.8): p is static, the link amounts
   grow linearly, sum of squares ~ t^2. So rho = sum psi^2 is not harmonic nor even static at a static solution. Squares of amounts at rest do not give the old counts.
B. Classical shadow T = (S8 entries)^2: columns sum to 1 (7/16 + 9/16). Real-space: stationary link counts f(x,b) = n(x+b)/12 + n(x)/24 solve the balance identically (residual 0, sympy);
   summing over b: n(x) = (2/3) mean8 n + n/3  <=>  n = mean8 n EXACTLY (any a-persistence: (C + 1 - a)/(2 - a) = 1 iff C = 1). Numerics: at C=1 complex k, lam = 1 is simple, no Jordan (ranks 7,7), eigenvector = formula to 5e-16,
   f >= 0 for n >= 0. Time modes: 2 lam^2 - C lam - 1 = 0 (checked 1e-15): diffusive, D = 1/24 per axis (cube side 1; numerics 0.0416665), other root -1/2 at C=1 (the 9/16 reversal: antipersistence).
   NOT the rule p(t+1)+p(t-1) = 2 mean p; it is C n(t) = 2 n(t+1) - n(t-1) (irreversible). Static sector exactly harmonic; positivity automatic; no Jordan block.
C. = A(ii). Clock N = alpha_T/omega_T: infinite at rest, 1 for light; old statics: N = 1 far from matter, 0 at the horizon. Opposite ends: C's counts are the traveller's, not the place's.
Failures: P-A predicted alpha_1 = 1 - O(grad^2): wrong in kind (it is 1/2). P-D (positive static amounts fine): true for p>0 uniform only; for nonuniform harmonic p the amounts are not static (Jordan block).
Slips: sed -i failed in this shell (U default arg fixed by hand); first run crashed on the same default.
Limits: the 1/2 and the Jordan structure checked at sampled momenta, k along y/x/z=0 only for the Jordan scan; classical walk checked in Fourier and one real-space identity, not on a bounded domain with a source.
