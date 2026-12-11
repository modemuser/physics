# Run 1297: copies, growth and skies (COS-050)

## Searched first
`registry.py find copies growth sky`, `find past cone whole layer`, `seen.py monoid wiring`, `seen.py lamplighter Heisenberg`.
Found: COS-050 (the question), COS-049 (copies below every gate in a left-cancellative monoid wiring, proven), COS-027 to COS-033 (bubble bound: cone meets layer T-d in at most min(N, 2^d)),
COS-029 (our inflation picture), COS-040/041 (alike = same gate; size of universe a guide), COS-042 (the screw: steps 0 and e_(t mod 3) on Z^3),
BOT-268 (holon), second read of the holon note (finite groups: copies and full skies but no growth; affine x+1, 2x: copies, thin skies; its next_test is this run).
Nothing found that counts past cones of lamplighter, Heisenberg, BS(1,3), PSL(2,Z) wirings.

## Tested
Gates are (x, t): x an element of a group (or Z^3 for the screw), t the layer. Gate (x,t) hands on to (x a_t, t+1) for each step a_t of layer t
(two steps; for the screw steps are 0 and e_(t mod 3)). Layer t = the set of x reached by a word of exactly t steps from the first gate (1,0).
Gates are time-indexed, so the graph is layered by construction; whether the plain element graph (gate = x alone) would be layered is checked
separately: it is layered only if no element occurs in two different layers (overlap check). Elements are compared exactly: tuples of Python integers
(Z^2, Heisenberg (a,b,c), affine (m,b) with m a power of the multiplier, lamplighter (lamp bitmask, position), 2x2 integer matrices with sign normalised for PSL,
residues mod 7 for SL(2,7)). Past cone of a gate at layer T: backward from x, parents x a^-1 kept only if in layer t-1 (an existing gate). "Full to depth t":
cone layer t equals the whole layer t (it is monotone: full at t implies full below). Reported: layer sizes, last growth ratio, count bound T/(1+log2 lambda) (lambda taken as max(ratio,1)),
the exact count bound (largest t with |L_t| <= 2^(T-t)), depth min/median/max over gates of layer T (all gates if the layer is small, else 300 of them chosen with a fixed seed 1297; flagged),
share profile of an earlier layer inside the cone for the deepest gate. Copies: sizes of the part below sampled gates against the whole (an exact consequence of COS-049, not a re-proof).
Wirings: free monoid, Z^2, affine BS(1,2) (x+1, 2x), BS(1,3) (x+1, 3x), Heisenberg (x, y), lamplighter (t, at) and (a, t), PSL(2,Z) with {T, ST} and {ST, ST^2},
SL(2,Z) with Sanov pair (free), SL(2,7) with the same pair (finite contrast), screw. Surface group and (2,3,7) triangle group: not run (see Limits).

## Predicted before (saved before the first real run)
1. Z^2 and Heisenberg: copies, layers grow polynomially (lambda -> 1), skies full to a depth proportional to T (Z^2: the middle gate T/2; a corner gate 0). Bound allows T, they reach about T/2 at best.
2. Exponential-growth wirings (affine, BS(1,3), lamplighter, PSL(2,Z), screw?) have thin skies: depth small, far under T/(1+log2 lambda).
3. Free monoid: cone is a thread, depth 0 or 1.
4. Nothing has layers keeping growing like doubling and skies full beyond T/2.
5. The screw (layers grow like t^3, polynomial) behaves like the Z^3 polynomial case: full to a depth proportional to T for a middle gate.

## Results (computed, exact integer counts; run.py, results.json, run.log; whole run 8 s)
Layer sizes agree with the second read's affine layers (1,2,4,8,16,31,58). Copies: for every wiring, the part below 20 sampled gates (layers 1 to Tmax-K) has the whole's layer sizes to depth 6 (4 for the tree/short ones); screw too, sizes equal after axis renaming (an exact consequence of COS-049, not a new proof).
Layering (a): the plain element graph (gate = x alone) is layered (no element in two layers) for the free monoid, Z^2, Heisenberg (layer = a+b), lamplighter with steps t, at, and the Sanov monoid. It is NOT layered for BS(1,2), BS(1,3) (ta = a^2 t: lengths 2 and 3), lamplighter with a, t (a^2 = 1), PSL(2,Z) with U of order 3, ST and ST^2, SL(2,7) and the screw (step 0 keeps a place). There the graph used is the time-indexed one, gates (x,t), layered by definition; the same x is a different gate in each layer. Layer t = elements with a word of exactly t steps.
Depth = largest t with the whole layer t in the cone (monotone in t). Exhaustive over all gates of layer T where the layer has at most 15000 gates (all T up to 40 for Z^2, 30ish for Heisenberg to T=24, BS(1,2) to T=16, PSL to T=18, screw to T=36); sampled (200 gates, seed 1297) beyond; the sampled maxima are lower bounds.
| wiring | layers (growth ratio at Tmax) | depth max at T | depth/T | bound T/(1+log2 lambda) | verdict |
| free monoid | 2^t (2.0) | 0 at T=14 | 0 | 7 | thread |
| Z^2 | t+1 (1.04) | 20 at T=40 (exact; median 10, min 0) | 1/2 | 38.6 | full to T/2 for the middle gate; corner 0 |
| Heisenberg | ~t^3 (1.13 at 24) | 6 at T=24 (exact), 6 at 28 (sampled) | about 1/4 | 20.3 | grows linearly, slope near 1/4 |
| screw | ~t^3/27 (1.08 at 36) | 18 at T=36 (exact; median 3) | 1/2 | 32.3 | full to T/2 for the best gate |
| BS(1,2) | ratio 1.62 | 1 at T=4..20 (exact to 16) | flat | 11.8 | thin, flat |
| BS(1,3) | 1.84 | 1 (exact to 12) | flat | 7.4 at 14 | thin, flat |
| lamplighter t, at | 2^t | 0 | 0 | | free, thread |
| lamplighter a, t | 1.618 | 1 | flat | 11.8 | thin |
| PSL(2,Z) T, ST | 1.618 | 3 to 4, plateau from T=10 (exact to 18) | falling | 11.8 | thin |
| PSL(2,Z) ST, ST^2 | 1.47 | 4 plateau (exact to 18) | falling | 12.9 | thin |
| SL(2,Z) Sanov | 2.0 free | 0 | 0 | | thread |
| SL(2,7) (finite) | stops at 336 | 9 at T=20, slope 1 from T=12 (depth T-11) | rising to 1 | 20 | full skies, no growth |
Share of an earlier layer inside the cone of the deepest gate: 1.0 up to the depth, then falling smoothly (Z^2 at T=40: 1.0 to layer 20, 0.45 at 28, 0.1 at 37; screw at T=36: 1.0 to 18, 0.75, 0.56, 0.42 ...; Heisenberg T=30: 1.0 to 6, 0.98 at 7, 0.82 at 9, 0.4 at 13; exponential ones fall from 1.0 at layers 0 to 1 or 4 to 0.0 by layer T: PSL 0.96 at 5, 0.26 at 9, 0.01 at 17).
Golden ratio: BS(1,2), lamplighter (a,t) and PSL(2,Z) (T, ST) all have last ratio 1.618 (computed; not looked into).

## Slips
- No coding slip found; the screw's layer sizes (1,2,4,8,12,18,27) match COS-042 as a check.
- Sampled maxima (T above the exhaustive limit) are lower bounds; a deeper gate may exist. For BS and PSL the exhaustive layers (to T=16 and 18) show the same plateau.
- My prediction 5 (screw behaves like Z^3 polynomial, full to a depth proportional to T for a middle gate): holds, and the screw's best depth is T/2 (the box has a middle gate), but its median gate is far lower (3 at T=36), unlike what I implied.
- Prediction 1 said Z^2 and Heisenberg reach T/2 at best: Z^2 does exactly, Heisenberg only about T/4.

## Limits
- Not run: a hyperbolic surface group and the (2,3,7) triangle group. An exact matrix representation needs a cubic number field with a square root for order-3 generators (or a surface-group presentation with a solved word problem); not built here. PSL(2,Z) = Z2*Z3 is the one hyperbolic-type (virtually free) group run. A finite-quotient chain would only give finite groups, which is the SL(2,7) case already (no growth).
- T to 16 to 20 only for the exponential wirings (sizes 10^4 to 10^5); the plateau in depth is seen, not proven. Positive monoids only (no inverses of the steps in the monoid); steps were chosen by me from the brief's list.
- Layers count words of exactly t steps; ball-growth is a different number (Heisenberg ball degree 4, layer degree 3).
- The bound used is a count bound, nothing more; a depth far under it says nothing on its own about why. Second read: for a group wiring with growing layers the tighter ceiling is T/2 (COS-044: the cone's slice at layer t is at most the forward layer T - t), which Z^2 and the screw meet exactly; by hand the depth of gate (a, b) of Z^2 is min(a, b). The opposite order of multiplication for the affine wiring also plateaus (depth 2 to T = 20).

## What it is and is not
Counted skies of eleven wirings. Not a proof for any of them, no Lean, not a derivation of the graph from bits and ticks (all wirings are put in). Sandbox-style discovery for COS-050, one round.
