# Run 2204: the atom and the nucleus sent back through the modem: what one holon, several holons and one frame hold (9 Dec)

Up to now the atom and the nucleus were found on the
space-time side (the walk on E12's net, fields in r), with the modem as a lens. This run asks the other way: what the
MACHINE (E8 holons, E9 frames, the day of 30 ticks) holds for an atom and for a nucleus.

Files: `predictions.md` (written before computing), `run.py`, `out.txt` (under 1 s, 60 MB peak; sympy, Fractions,
one numpy loop for the Coxeter orbits).

## Searched first
`registry.py find holon atom frame` (26 records; relevant CRY-1705, CRY-1706, CRY-1936, CRY-1941), `registry.py find
surface nucleus logistic` (CRY-1993 only), `seen.py periodic table frame 120`, `seen.py tensor power 248 hydrogen
level`. Read: runs 2196 to 2203 (lab notes of 2198 in full, the others through their records); CRY-1867, 1868, 1883,
1887, 1888, 1987 to 2009 with their open notes. Found before this run: CRY-1987 already has 248^(x)k holding levels
up to n = k + 1 with top multiplicities 12, 146, 1800, 22470, 283752; CRY-1988 one E8 holds n = 1..4 at most (over
all so(4) in so(16)); CRY-2005 the two SO(4)s give the same 248 character. No record has: the bound that forces
k_min, the periods in holons, the 120 of a frame matched piece by piece against Madelung's 120, heights against
shells, or an inside/surface share of the place counts.

## Tested
(1) the least number of holons whose product holds hydrogen's (j,j), j = (n-1)/2, n = 1..7, for the 248 and for its
12 (1/2,1/2) part; the oscillator shells as SO(4) and SO(3) multiplets; the periods in holons.
(2) affine E8's marks recomputed; squared marks, heights of the 120 positive roots, the slabs, and the Coxeter orbits
set against Madelung's groups 2, 2, 8, 8, 18, 18, 32, 32 and the oscillator's shells.
(3) the inside/surface share of a nucleus closed on n places, against the modem's share
alpha(phi) = 1/(1 + e^(2 phi)) in a linear phi.

## Results

### (1) Holons per level (proven by hand given CRY-2005's branching; computed exactly)
Under either SO(4) (equal characters, CRY-2005)

$$248 = (1,0) + (0,1) + 12\,(\tfrac12,\tfrac12) + 32\,(\tfrac12,0) + 32\,(0,\tfrac12) + 66\,(0,0),$$

every piece has $j_1 + j_2 \le 1$, so $248^{\otimes k}$ has $j_1 + j_2 \le k$ and hydrogen's level $n$, the
$(j,j)$ with $2j = n-1$, needs

$$k_{\min}(n) = n - 1 \qquad (n \ge 2;\ n = 1 \text{ at } k = 0).$$

Forced by the bound and attained (computed, n = 1..7: k_min = 0, 1, 2, 3, 4, 5, 6). At $k = n-1$ only the pieces with
$j_1 + j_2 = 1$ enter, with as many $(1,0)$ as $(0,1)$:

$$\mathrm{mult}(j,j) = \sum_a \binom{k}{a}\binom{k-a}{a}\,12^{\,k-2a} = 12,\ 146,\ 1800,\ 22470,\ 283752,\ 3621044,$$

CRY-1987's numbers for k = 1..5 recovered, k = 6 new; of these $12^k$ (144 of 146 at k = 2) are pure chronon-pair
words, the rest mix in $(1,0)\otimes(0,1)$ (rotation times gauge on Fock's reading, CRY-2005). With the 12-part
alone, $(j,j)$ sits in the k-th power iff $k \ge n-1$ and $k \equiv n-1 \pmod 2$.

Periods in holons (computed from the orbitals of each period):
- Madelung-group picture (group k carries hydrogen's level ceil(k/2), CRY-1998): **0, 1, 1, 2, 2, 3, 3**;
- principal-n picture (period P reaches n = P): 0, 1, 2, 3, 4, 5, 6.
They agree for periods 1, 2 and part from period 3. Only the first is the brief's; it needs CRY-1999's hidden SO(4)
whose irreducibles are the n + l groups, which nobody has built.

**The picture "nucleus inside one E8, atom across holons" is not forced.** The nucleus's oscillator shell N is
$\mathrm{Sym}^N(\tfrac12,\tfrac12)$ (CRY-1992); by the same bound it needs **N holons** (computed N = 0..5: 0..5),
and under the diagonal SO(3) the stretched state l = N needs N holons too. Counted as SO(4) or SO(3) multiplets the
nucleus is exactly as "across" as the atom: shell N in N holons, level n in n - 1. The nucleus fits one E8 only under
the place grading of the roots (CRY-1883: shells n(n+1) = 2, 6, ..., 72 partition the 240). So the split is a
reading that rests on which grading is called the nucleus's: roots by places (inside) or multiplets of SO(4) (across).

### (2) The frame (computed exactly; the matchings are exhaustive over block partitions)
- Affine E8's marks (null vector of the affine Cartan matrix, a_0 first, Bourbaki order): 1, 2, 3, 4, 6, 5, 4, 3, 2;
  sum 30 = h; squares 1, 4, 9, 16, 36, 25, 16, 9, 4, **sum 120**.
- **No piecewise matching with Madelung.** The nine squared marks cannot be cut into blocks summing to
  2, 2, 8, 8, 18, 18, 32, 32 (0 ways), nor to 1, 1, 4, 4, 9, 9, 16, 16 + 60 (0), nor 2, 8, 18, 32 + 60 (0), nor
  1, 4, 9, 16 twice + 60 (0), nor four days 30, 30, 30, 30 (0). The only one that exists is one hydrogen day
  1, 4, 9, 16 + 90 (4 ways), which is trivial (marks 1..4 are there). Only the total 120 matches.
- **Heights of the 120 positive roots** (8, 7, 7, 7, 7, 7, 7, 6, 6, 6, 6, 5, 5, 4, 4, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1,
  1, 1, 1 for heights 1..29), cut from the top: **2, 2, 8, 8** come out exactly (heights 29-28, 27-26, 25-21,
  20-18), then 21 instead of 18. From the bottom it fails at once (8). All 240 by |height| from the top against the
  oscillator shells: **2, 6, 12, 20** exact, then 32 instead of 30; against the spin-orbit shells: 2, 4, then 10.
  So Madelung through k = 4 (Ca, 20) is the top 20 positive roots by height, and the oscillator through N = 3 (40)
  the top 40 roots by |height|; both break at the next group.
- Slabs: E_n roots 2, 4, 8, 20, 40, 72, 126, 240 share 2, 8, 20, 40, 240 with the oscillator (known, CRY-1883);
  E_n positive roots 1, 2, 4, 10, 20, 36, 63, 120 share 2, 4, 20, 120 with Madelung's A, at shifted indices.
- The day and the frame (by hand): the Coxeter element's eight orbits are 30 roots each, and since $c^{15} = -1$
  each holds exactly 15 positive roots (computed: 15 in each). A day of 30 = $1 + 4 + 9 + 16$ = hydrogen's orbitals
  through n = 4, the most one E8 holds in any so(4) of so(16) (CRY-1988); 60 with spin; 4 days = 120 = Madelung
  through k = 8 = the positive roots = the squared marks; 240 = 8 days = the oscillator through N = 7. Run 2198's
  $\mathrm{osc}(2m-1) = 2A(2m) = 4H(m)$ rechecked: (8, 8), (40, 40), (112, 112), (240, 240). **All of this is count
  matching with no map of states**; a lead.

### (3) The surface (computed exactly; the logistic test in digits)
For the nucleus closed on the first n places, inside = the roots on the first n - 1 places:

$$f(n) = \frac{\mathrm{osc}(n-1)}{\mathrm{osc}(n)} = \frac{n-1}{n+2},\qquad \text{surface } \frac{3}{n+2},\qquad u = \omega - \alpha = 2f - 1 = \frac{n-4}{n+2}.$$

Inside 0, 1/4, 2/5, 1/2, 4/7, 5/8, 2/3, 7/10 for n = 1..8. Surface 3/(n+2) is a sphere's $3d/R$ with $d = 1$,
$R = n + 2$ (to first order). **Half-way at n = 4: 40 nucleons, inside 20 = surface 20** (the doubly closed
calcium-40; a count reading).
- **Logistic in a linear phi: fails.** logit f = ln((n-1)/3); its second differences are -0.288, -0.118, -0.065,
  -0.041, -0.028, not 0. It is the modem's omega exactly at $\varphi = \tfrac12\ln\frac{n-1}{3}$, a logarithmic
  Mercator coordinate, but that is empty: every Moebius ratio in n is a logistic of a log.
- The whole-E8 share osc(n)/240 = 1/120, 1/30, 1/12, 1/6, 7/24, 7/15, 7/10: logit differences 1.41, 0.97, 0.79,
  0.72, 0.75, 0.98, not constant (the edge at n = 8 is hard, a logistic never reaches 1). Guide only: a straight
  logit on n = 2..6 gives a = 1.25 places, n0 = 6.1, residuals up to 0.09.
- No a/R and no r_v as a count. The per-shell spin-orbit/oscillator ratio is (n^2 - n + 2)/(n^2 + n): 1, 2/3, 2/3,
  7/10, 11/15, 16/21, 11/14, 29/36 = 0.806 at the last shell; it enters run 2194's window 0.80 to 0.85 only at
  n = 8 and tends to 1, so it is not a fixed ratio; noted, not claimed.

## Predictions: held and failed
- P1a, P1b, P1c, P1d, P1e: held (P1c's k = 6 value was not predicted numerically).
- P2a: held (order of the marks as recomputed: 1, 2, 3, 4, 6, 5, 4, 3, 2). P2b: held, no piecewise matching.
  P2c, P2d: held (the heights were counted by hand before the run). P2e: held. P2f: held as a count.
- P3a, P3b, P3c, P3d: held.
- No prediction failed. That is itself a warning: most of this run was settled by hand before computing.

## Slips
- In run.py the period-1 branch is written twice (harmless; output checked against the hand list).
- The brief's "0, 1, 1, 2, 2, 3, 3" is the Madelung-group picture; in the principal-n picture the periods need 0..6.

## Limits
- The 248's SO(4) branching is CRY-2005's, taken as input, not recomputed here; both SO(4)s give it, so (1) holds as
  characters for both; conjugacy not shown.
- "A holon carries one chronon pair" (one (1/2,1/2) factor) is CRY-1996's reading; on the Kustaanheimo-Stiefel
  reading (CRY-1990) the 12 (1/2,1/2) are not hydrogen's states and k counts something else.
- Tensor products of holons are a choice of how holons combine; symmetrisation over identical holons not imposed
  (it would lower multiplicities, not k_min, since the top (j,j) is in the symmetric power).
- The place grading and the A8 picture of the roots (CRY-1887) are taken as given; one choice of the singled-out
  place.
- No Lean. The k_min bound is a two-line argument a short Lean file on SU(2) x SU(2) weights could hold.

## New relative to
- CRY-1987: the bound $j_1 + j_2 \le 1$ makes k_min = n - 1 forced (there only computed); the closed form of the
  top multiplicity and k = 6; the parity rule of the 12-part; the periods in holons.
- CRY-1992 / CRY-1883: the nucleus's shell N needs N holons as a multiplet, so "inside one E8" holds only under the
  place grading.
- CRY-1998 / run 2198: the frame's 120 against Madelung's 120 piece by piece (no match), heights (match through
  k = 4 / N = 3, then break), a day = hydrogen's n <= 4, Coxeter orbits of 15 positive roots.
- CRY-1883 / CRY-1993: the inside share (n-1)/(n+2) and the half-way at 40; not a Woods-Saxon logistic in a linear
  coordinate.
