# Run 2282: the electron's checkerboard as a sum of signed histories (Feynman diagrams in time)

## Searched first
As run 2281 (same day), plus CRY-1575 (the 18: #{t: <W^t e_L, chi> = -1}; a mass is the amount on the joining root
times how often they meet), run 2271 (chains, no hierarchy by counting), run 2272 (the screen: order-one shares).
No signed sum over histories in the registry; no E8 structure constants in the package.
New: E8's structure constants (the standard bimultiplicative sign) and the sum over signed histories.

## Rules (put in, counted)
- A line is a root that ticks: a -> W a each tick (W the standard order; the tick's own lift to signs on E_a is NOT
  included: a put-in, said here).
- The vacuum: the roots at each holon, fixed. Mass corners: the line meets one of the 20 Higgs-shaped vacuum roots h
  (L or Lbar with charge 0, labels read at tick 0) when <a, h> = -1 and becomes a + h, amplitude g eps(a, h), with
  eps(a, b) = prod_ij e_ij^(a_i b_j), e_ii = -1, e_ij = -1 for i < j joined in the diagram, else +1.
- One tick: the line ticks, then may take one corner. The electron's amplitude to be itself after N ticks:
  A_k(N) = sum over histories with k corners from e_L back to the same root, signed; C_k(N) the same unsigned.
- Positions on the screen are not weighed here (run 2272: order-one shares); this run asks only about time and sign.

## Predictions
1. k = 0: the free line returns only at N = 30, 60, ...
2. Odd k vanish (each corner changes Y by 1/2).
3. Signs cancel some but not most: |A_2| / C_2 between 0.1 and 1. A ratio below 1e-3 would be the seed of a hierarchy.
4. The ten e_L roots differ (by family), within a factor of a few.

## Results (exact integers; `out.txt`)
- Structure constants: antisymmetric; Jacobi holds on 656,640 triples with the Cartan terms (0 failures).
- Vacuum: 20 Higgs-shaped roots; a root can meet 0, 4, 6 or 10 of them; e_L meets 6 on every tick.
- k = 0: the left electron's line returns every 10 ticks (its tick orbit is 10, three times a day). Prediction 1 FAILED
  (30 was predicted).
- Odd k vanish. Prediction 2 held.
- Returns with k = 2, 4, 6 corners, |A_k| / C_k: one day 0.03-0.04, 1e-3-1.5e-4, 7e-5-2.5e-6; this is what random signs
  give (|A| ~ sqrt C: 1/sqrt 1050 = 0.031, 1/sqrt 1e6 = 1e-3). Over eight frames the signed sums are far above random
  (k = 2: 0.032 and 0.096 against 0.0037): coherent. The signs alternate with k (-, +, -), as an oscillation does.
  Prediction 3 as worded FAILED (0.03-0.1, not 0.1-1), but not by a hierarchy: the one-day cancellation is random-like.
- The ten e_L fall into two classes of five, by whether the two families of their pair are neighbours or second
  neighbours on the ring of five (amplitudes differ by 3.0, 5.3, 9.3 at k = 2, 4, 6). Prediction 4 held.
- The day's mass matrix (first order, signed: D1 = sum_t P^(30-t) M P^t, block e_L -> e_R): entries 0, +-3, +-9.
  The -9 joins e_R of family a to e_L of the pair {a-1, a+1} (its two neighbours on the ring); 0 whenever the pair
  holds a (as run 2280). Eight days give exactly eight times one day: days add coherently, no further suppression.
  Singular values 3 sqrt(17 + 2 sqrt5) (twice), 3 sqrt(17 - 2 sqrt5) (twice), 3 sqrt2: 13.90, 13.90, 10.62, 10.62,
  4.24. Unsigned: 63.6, 26.0 (four times). Random signs: smallest about 5.9.
## Reading
- The five families of one E8 give exactly three distinct masses: the ring of five's Fourier modes k = 0 (one), +-1
  (two), +-2 (two), i.e. the steady part, the screen V(5,1) and the hidden plane V(5,2). Three masses from five
  families is a lead for three generations; the ratios 1 : 2.50 : 3.28 are not the leptons' (1 : 207 : 3477), and
  the pairs are degenerate.
- No hierarchy from signed histories in one E8 over a day or eight frames: masses per tick g x (0.14, 0.35, 0.46).
- Put in: the vacuum's 20 roots, one corner a tick, no sign on the tick's lift, g.
