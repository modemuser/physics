# run2144: predictions, written before any script of this run was run (7 Dec)

## The coordinator's (given to us before the run, verbatim)
"A lone root copies itself outward at one pixel a tick, as in Fredkin's rule. A dense random start dies within a few
ticks, because the sum of four random roots is rarely a root. Sparse starts settle into blinking patterns of period 2.
No glider with four neighbours. With eight I do not predict. Not reversible."

## Mine (by hand, before running)
P1. Addition: 2 roots add to a root iff <a,b> = -1: 240 x 56 = 13440 of 57600 ordered pairs (7/30); zero: 240 (1/240).
    Every occupied count m >= 1 allows a birth (a root plus cancelling pairs, or a chain of products -1); the share
    falls with m but not to zero (guess: a few per cent at m = 4, of order 1 per cent at m = 8).
P2. W drops out exactly: W(sum) = sum of W, W keeps norms; state_W(t) = W^t state(t).
P3. The dynamics of a seed depends only on the Gram matrix of its roots (all later states are integer combinations).
P4. THEOREM expected (by hand): on the infinite plate, in all four neighbourhoods, the pixel just outside the extreme
    corner of any finite pattern has exactly ONE occupied neighbour, so it is born. Hence the bounding box of every
    finite pattern grows by exactly one pixel a tick on every side: no finite still life, no finite oscillator, no
    glider, nothing dies, in N4, N4+, N8, N8+. The zoo of finite seeds will be empty: every seed "grows".
P5. A lone root r: the rule restricted to one root is the two-state rule "born iff exactly one occupied neighbour"
    (B1; with the pixel itself counted, an alone pixel also stays). It agrees with Fredkin's parity rule until some
    pixel first has 3 occupied neighbours; I expect it to differ from the parity rule within about 8 ticks, and NOT to
    replicate cleanly at t = 2^n in every neighbourhood (maybe in N4).
P6. Soups (torus): a soup does not die and does not settle to period 2. Low density grows (about n d per tick, n the
    neighbourhood size), density 100 per cent drops in one tick to the share of n-tuples that add to a root and then
    grows back. All densities meet at one fluctuating steady share, near the fixed point of
    d' = sum_m C(n,m) d^m (1-d)^(n-m) P_m (P_m = share of m-tuples adding to a root). No cycle found in 500 ticks at
    L = 32, 64 (guess: steady share 0.2 to 0.4 for N4, lower for N8).
P7. Two roots: product -2 at the same front: annihilate where fronts overlap; -1: fuse into a + b where exactly one of
    each arrive, roots in use become the six of an A2; 0, +1, +2: kill each other where they overlap, no new root ever
    (only a and b in use).
P8. Not reversible (every state whose sums are all non-roots maps to the empty plate). Total vector sum NOT kept
    (the linear rule would multiply it by n; killing breaks that). Kept: the lattice spanned by the starting roots; for
    N4 and even L the two colours of the checkerboard never mix (two independent plates).
P9. Superposition holds exactly until the two fronts first share a pixel (tick = half the distance), and fails from
    then on: fronts do not pass through each other.
P10. Wallpapers on a torus (not finite patterns): stripes a, b, c with a + b + c = 0 (an A2 triangle), period 3, are a
    still life in N4 (c_(i-1) + c_(i+1) + 2 c_i = c_i), a period-2 blinker in N8 (-c_i), and die in N4+ and N8+.
P11. In-place update differs from the synchronous one already for a lone root (a raster sweep smears it along the sweep).
