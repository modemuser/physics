# Run 2216: predictions (written before any computation)

9 Dec 2026. Born's premise Z4 (monotonicity / continuity for weights not reached exactly). Searched first:
`registry.py find monotonicity continuity Born`, `find irrational weight growth limit`, `find reals enter continuum
observer angle`; `seen.py monotone continuity chance`, `seen.py Galois twist Born chance`, `seen.py Clifford T dense
Hadamard eighth turn`. Found: CRY-2026..2029 (runs 2212-2214), BOT-115 (open: "where do the reals enter?"),
BOT-116/117 (finite box: fractions only; an irrational mean needs infinitely many states; a whole-number rule on the
tick count reaches sqrt2 - 1), BOT-255 (exact turns of stream means are quarter turns only), BOT-319 (golden share
irrational), CRY-1118 (the 240 roots = a 600-cell and its Galois conjugate), WAL-192 (the quarter-turn box is
Clifford; an eighth-turn latch has no finite order), memory "angles continuous, stage counted" (1 Dec).
Nothing on the map asks whether Born's monotonicity follows from counting, or names a Galois twist of the chance.

Premises carried in from runs 2212-2214: Z0L (the chance of a reading of a system is a function of that system's
reduced state; Z0 and Z2 merged), Z1 (covariance under turns that permute the reading's projectors), Z3 by counting
(a chance is a share of marked meetings, each with one finest joint label; coarse readings forget), and with it
positivity (a share is >= 0) and "zero weight, zero count".

## Q1 (a) The dyadic sandwich, on the continuum of states
For weight x (irrational), k >= 1, n = floor(2^k x), r = x - n/2^k, r'' = 2^-k - r: the state
  Psi_k = sum_{j<n} 2^{-k/2}|0,0>_AF|j>_C|e_j> + (sqrt r |0,0> + sqrt r'' |1,1>)|n>_C|e_n> + sum_{j>n} 2^{-k/2}|1,0>|j>|e_j>
has rho_A = diag(x, 1-x) exactly (F kills the off-diagonal), every C-cell has weight 2^-k, and a cell-permuting turn
U = sum_j |pi j><j| (x) V_j on AFC is undone by a permutation of E. Prediction: all checks exact for
x = (3+sqrt5)/8 and 3/8 + sqrt2/4, k = 1..4. Then by Z0L, Z1, Z3, positivity, zero-count:
  n/2^k <= p(A=0) <= (n+1)/2^k  for every k,  so p = x.
Monotonicity is then a theorem, not a premise. Proven by hand, checked exactly.

## Q2 (a) On the reached set only, monotonicity does NOT follow (my main prediction)
The Galois automorphism tau: zeta8 -> zeta8^3 (sqrt2 -> -sqrt2, i -> -i) commutes with complex conjugation, so
p_tau(Psi) := Born(tau Psi) is a chance assignment on every state with amplitudes in Z[zeta8, 1/2] that satisfies Z0L,
Z1, Z3, positivity, normalisation, and Born on every rational (hence every dyadic) weight, but gives
p_tau = sigma(x) = 3/8 - sqrt2/4 (about 0.021) at x = 3/8 + sqrt2/4 (about 0.729). Not monotone. Mixtures
p_t = t Born + (1 - t) p_tau are valid too. Prediction: every reached state (2 lines depth 12, 3 lines depth 7)
passes: |tau z|^2 = sigma(|z|^2) >= 0, sum 1. And the sandwich's auxiliary states are NOT reached: sigma(r) < 0 once
n/2^k > sigma(x) (weights of reached states are totally non-negative). So the sandwich needs states outside the
counted stage.
Icosians: the same with sqrt5 -> -sqrt5: (3+sqrt5)/8 -> (3-sqrt5)/8.

## Q3 Density
Reached weights are dense in [0,1] (dyadics, yes). Predicted: the reached pairs (w, sigma w) are spread, so near any
w the twisted chance jumps: within |w - 1/2| < 0.05 the values sigma(w) span more than 0.5 at 3 lines depth 7.
Positivity alone allows a whole interval of mixtures (t in about [0, 1], widening slightly at finite depth).

## Q4 (b) What must be put in
Any one of: the premises hold on the continuum of amplitudes (the observer's continuous angle); or p is continuous
at one point; or p is monotone. Each kills every t < 1. Prediction: the smallest is "continuous at one point"
(the reached pairs are dense in the region w, sigma w in [0,1]).

## Q5 (c) The growing tape
Substitution tapes: Fibonacci (a -> ab, b -> a; a-share 1/phi) with blocks of 4 marks gives 1/2 + 1/(4 phi)
= (3+sqrt5)/8; Pell (a -> aab, b -> a; a-share 1/sqrt2) with blocks of 8 gives 3/8 + sqrt2/4. Predicted: shares are
rationals converging to the weight, error ratio per frame -> lambda2/lambda1 (-1/phi^2, (1-sqrt2)/(1+sqrt2)),
discrepancy bounded (Pisot). The limit is the dominant (observer's) embedding, x not sigma x. A whole-number rule on
the tick count, floor((3N + isqrt(8N^2))/8), also reaches x with discrepancy < 1, and the same rule with - isqrt
reaches sigma x: equally simple. Prediction: the limit exists and equals x, but it is NOT forced: the growth rule is
chosen per weight, and identifying lim share with p(Psi_x) is continuity again.

## Verdict predicted
Z4 is reduced, not removed: monotonicity follows (sandwich) once the chance is defined on the continuum of states;
on the counted stage alone (the states the events reach) it cannot follow, because of the Galois twist. What is put
in: "the amplitudes are the observer's continuum" (or continuity at one point). It is the place the reals enter
(BOT-115).
