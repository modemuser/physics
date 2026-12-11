# Run 2205: the same holons for the atom and the nucleus; what a trace between two holons is on E8's lattice; the clique bound (9 Dec)

The coordinator's hand check: one holon carries one chronon pair (1/2,1/2) = R^4; N holons
carry Sym^N(R^4); the atom's level n = N + 1 is its trace-free part, the nucleus's closure the whole of it.

Files: `predictions.md` (before computing), `run.py`, `out.txt` (35 checks, all PASS; 4 s, 68 MB peak). Exact
integers, Fractions and sympy for (1) to (3); (4) numpy eigenvalues, each checked to be a half-integer to 1e-9.

## Searched first
`registry.py find clique holons nucleus` (CRY-1928, CRY-1947, CRY-2010 hold 2 of 3), `registry.py find trace
contraction harmonic` (EIN/MAT records on harmonic fields, not this), `seen.py symmetric power holons trace`,
`seen.py mutually adjacent magic`. Read: run 2204 (lab notes and out.txt), run 2202's and 2198's lab notes, records
CRY-1883, CRY-1887, CRY-1888, CRY-1992, CRY-1996, CRY-2006, CRY-2008, CRY-2009, CRY-2010. Found before this run:
CRY-1992 (oscillator closure = 2 dim Sym^N, atom = trace-free part, a reading), CRY-1996 (level n as n - 1 symmetrised
traceless copies of the pair, trace = det = 1), CRY-2010 (shell N needs N holons, level n needs n - 1), CRY-1887 (nine
mutually adjacent pixels, no tenth; osc and spin-orbit numbers on n + 1 pixels), CRY-2008 (the bracket is the
difference channel, a.b = -1). No record has: the trace of two chronon pairs placed on E8's lattice, the spin-orbit
closure as Sym^(N-1) plus the harmonic's stretched top, the clique bound set against the last closures, or a spectrum.

## Tested and predicted
See `predictions.md`. In short: (1) the three identities and their SO(4), SO(3) branchings, Madelung the same way;
(2) under E8 > SO(16) > SO(4) x SO(12) (D8 coordinates {1,2} | {3..8}), where the 48 roots of (4,12) are
r = w + u with w the R^4 index and u one of 12 copies of the chronon pair, which raster relation carries the SO(4)
trace w' = -w; (3) the clique bound against the last closures, three countings; (4) a tiny spectrum on a clique.

## Results

### (1) The identities (proven by hand; computed exactly, N <= 30, characters N <= 8)
$$\mathrm{Sym}^N(\tfrac12,\tfrac12) = \bigoplus_{k=N,N-2,\dots}(\tfrac k2,\tfrac k2),\qquad 2\binom{N+3}{3} = 2\sum_{k\equiv N}(k+1)^2 = 2, 8, 20, 40, 70, 112, 168, 240 .$$
The atom's level $n = N+1$ is the top, $(\tfrac N2,\tfrac N2)$, $(N+1)^2$ states; the atom's closure through $n$ is
$2[\binom{n+2}{3}+\binom{n+1}{3}]$ = polynomials of degree $\le n-1$ on $S^3$ (traces removed = restricted to the
sphere); the nucleus's is $2\dim\mathrm{Pol}_N(\mathbb R^4)$ (traces kept). Under the diagonal SO(3) the shell is
$l = N, N-2, \dots$; with spin, $j = N+\tfrac12$ occurs once in $\mathrm{Sym}^N\otimes\tfrac12$ and not in
$\mathrm{Sym}^{N-2}\otimes\tfrac12$ (computed N <= 8). Hence, exactly,
$$\underbrace{2\binom{N+2}{3}}_{\text{all of }N-1\text{ holons, traces kept}} + \underbrace{2(N+1)}_{j=N+\frac12,\ \text{top of the harmonic of }N\text{ holons}} = 2, 6, 14, 28, 50, 82, 126, 184 .$$
**The spin-orbit closure is the nucleus's whole Sym^(N-1) plus the stretched top of the atom-type (trace-free)
part of N holons.** The intruder is the one piece of the next shell that is purely harmonic. Standard shell-model
content (intruder = j = N + 1/2 of shell N); the SO(4) placing is new as a statement here.

Madelung (computed): group k carries hydrogen's level ceil(k/2) (CRY-1998), so ceil(k/2) - 1 holons trace-free
(0, 0, 1, 1, 2, 2, 3, 3). Two further identities:
$$A(2m) = \binom{2m+2}{3} = \dim\mathrm{Sym}^{2m-1}(\mathbb R^4),\qquad A(2m-1) = \binom{2m+1}{3} + m,\qquad g_{2m-1}+g_{2m} = (2m)^2 .$$
So Madelung through group 2m, with spin, is all symmetric states of 2m - 1 holons, traces kept, without spin; a pair
of groups is one odd harmonic without spin. The first is run 2198's osc(2m-1) = 2A(2m) restated, not new. **Why twice:
no representation reason found**; only these dimension identities (as predicted). The tetrahedral numbers 4, 20,
56, 120 for Madelung's even closures are, I believe, known in the periodic-table literature (Janet's left-step table
in tetrahedral form; from memory, not checked).

### (2) What a trace between two holons is on E8's lattice (computed exactly; the holon reading is a reading)
Ordered pairs of (4,12) roots, $r = w+u$, $r' = w'+u'$ (2304 pairs), with $\Delta = r + r'$ (two steps composed):

| SO(4) | copies | a.b | Delta | channel (CRY-2008) | pairs |
|---|---|---|---|---|---|
| w' = -w (trace) | u' perp u | -1 | root u + u' in (1,66): **adjacent, a closed triangle** | difference (bracket) | 480 |
| w' = -w (trace) | u' = u | 0 | 2u, norm 4: **two apart** | sum | 48 |
| w' = -w (trace) | u' = -u | -2 | 0 (Cartan) | sum | 48 |
| w' = w | perp / = u / = -u | 1 / 2 / 0 | norm 6 / 8 / 4 | diff (norm 6) / sum / sum | 480 / 48 / 48 |
| w' perp w | perp / = u / = -u | 0 / 1 / -1 | norm 4 / 6 / root in (6,1) | sum / diff / bracket | 960 / 96 / 96 |

On each $V_u\otimes V_{u'} = 4\otimes4 = (0,0)+[(1,0)+(0,1)]+(1,1)$ (exact Casimir eigenspaces 0, 4, 8; the Casimir
is 3 on every copy), the Lie bracket and the lattice algebra $e_ae_b = \varepsilon(a,b)e_{a+b}$:

| copies | (0,0) the trace | (1,0)+(0,1) | (1,1) harmonic |
|---|---|---|---|
| same, u' = u | no bracket; sum channel, rank 1, lands on $e_{2u}$ (norm 4) | difference, norm 6 | no bracket; sum channel, rank 4, lands on $e_{2r}$ (norm 8) |
| perpendicular | **bracket, rank 1, on the root u + u'** (difference channel) | sum, norm 4 | no bracket; difference, norm 6 |
| opposite, u' = -u | bracket into the Cartan; sum to $e_0$ | bracket rank 6 (so(4) and Cartan) | no bracket; sum, norm 4 |

Exact statements:
- **The harmonic part is never bracketed and never lands on an adjacent or coincident pixel** (norms 8, 6, 4);
  the trace always lands 4 closer in squared length, $|\Delta_{\rm harm}|^2 = |\Delta_{\rm trace}|^2 + |2w|^2$:
  the trace is the SO(4)-neutral pair of steps, the harmonic top the pair that goes straight out. In the same copy
  the harmonic's top is $e_{2r}$, two steps along one root: **the straight induced chain**.
- **The trace sits on an adjacent pair (a closed triangle, CRY-1888) only between perpendicular copies, and there
  through the bracket: the difference channel**, not the sum channel.
- **For identical copies, the case CRY-1996 uses (symmetrisation automatic only for the same pair), the trace is the
  sum channel at a.b = 0: the two pixels are two apart, not adjacent; there is no bracket at all** (like roots,
  CRY-2008, extended to like copies).
- The sum channel of one copy separates exactly: trace to $e_{2u}$, harmonic to the four $e_{2r}$, antisymmetric to
  the difference channel. (My private expectation, not in predictions.md, was that the harmonic's zero weight would
  also land on $e_{2u}$; it cancels there.)

So the lead "the nucleus keeps traces because its holons are mutually adjacent; the atom removes them because its
holons need not be" holds in a weaker form: **only the trace can sit on adjacent pixels; the harmonic never does.**
It fails in the brief's form "adjacency = sum channel": adjacency carries the trace through the difference channel,
and identical copies put the trace two apart. A 9-clique (found, no tenth rechecked) has under this SO(4) x SO(12)
edges 15 in (1,66), 12 in (4,12), 1 in (6,1), 8 spinor, the same for all 28 choices of the SO(4) coordinate pair: the
clique is not made of chronon-pair edges alone.

### (3) The clique bound (computed exactly; the counting is a choice)
| holons needed for shell N | last shell on one 9-clique | last oscillator closure | last spin-orbit closure |
|---|---|---|---|
| N (CRY-2010's tensor count) | 9 | 440 | 350 |
| N + 1 (a centre holon) | 8 | 330 | 258 |
| N + 2 pixels (CRY-1887: osc(n) and series(n) on n + 1 pixels, n = N + 1) | 7 | 240 | **184** |

Observed (from memory): neutrons close to 126 (lead-208), protons to 82; 184 is the predicted neutron number of the
island of stability, not reached. **No counting ends the series at 126.** Only CRY-1887's pixel count ends it on the
clique, at 184 (9 pixels), with 126 on 8 pixels. The neck-out that follows if that count is the nucleus's: **184 is
the last spin-orbit closure; no shell closure beyond it (no 258)**. The two other countings allow 258 or 350 and are
not bounded by the clique where nuclei end. Not decided which counting is the nucleus's: CRY-2010's holons are tensor
factors, CRY-1887's pixels are points; the two differ by 2 and nothing here maps one onto the other.

Atoms: induced chains (consecutive pixels adjacent, all others neither adjacent nor equal) from a pixel number 240,
43,920 = 240 x 183, 8,007,120 for 1, 2, 3 steps; straight chains $x + kr$ are induced for every length (by hand).
The atom's n - 1 holons fit on the raster for every n; nothing bounds them. That part of the lead holds trivially.

### (4) A tiny spectrum (computed in digits, eigenvalues half-integers to 1e-9; by hand by Schur-Weyl and Brauer)
k = 2..5 holons, one R^4 each, couplings on every pair (a clique):
- sum channel attractive, $H = -\sum P_{\rm sym}$: lowest band Sym^k, **10, 20, 35, 56** = C(k+3,3). Held.
- difference channel repulsive, $+\sum P_{\rm anti}$: lowest band Sym^k again; attractive: $\Lambda^k$ (6, 4, 1; at
  k = 5 the next band, 16). **The brief's "difference channel gives (N+1)^2" fails**, as predicted: the SO(4) trace
  is symmetric in the two holons and lies in the sum channel of the swap.
- **The harmonic 9, 16, 25, 36 is the lowest band only with the trace repelled**, $H = -\sum P_{\rm sym} + \sum K_{ij}$,
  $K = |\delta\rangle\langle\delta|$; trace attracted gives 1, 4, 1, 4. On Sym^k, $\sum K = \tfrac12[k(k+2) - m(m+2)]$
  on $(\tfrac m2,\tfrac m2)$. In E8 terms (from (2)): repelling the trace between identical copies is repelling the
  sum-channel pair two apart; for perpendicular copies it is repelling the bracket.

## Predictions: held and failed
- P1a, P1b held; P1c held (no reason for 'twice', only dimension identities).
- P2a, P2b, P2c, P2d, P2e held. The separation of trace and harmonic inside one copy's sum channel was not predicted.
- P3a, P3b held (the third chain count was not predicted numerically).
- P4a, P4b, P4c held. The brief's hope for the difference channel failed, as I predicted.
- Nothing I wrote down failed; most of it was settled by hand first (said in predictions.md).

## Slips
- run.py carries two dead lines (a NAMES dict and an unused `swap` lambda) from editing; harmless.
- First run crashed on an immutable sympy matrix (fixed, no result changed).

## Limits
- "One holon carries one chronon pair" and "a copy u is a holon's pair" are readings (CRY-1996); which SO(4) in E8
  is the atom's is not settled (CRY-1987 vs CRY-1990); here the SO(4) of SO(4) x SO(12) in the D8 of E8.
- The Lie bracket and the lattice algebra use one cocycle (Frenkel-Kac, Bourbaki order); the ranks are
  cocycle-independent up to signs, not rechecked in other conventions.
- "Two steps composed" (Delta = r + r') is how a pair of chronon-pair roots is placed on the raster: a reading.
- The clique table rests on a choice of counting; the observed and predicted magic numbers are from memory.
- (4) is Schur-Weyl/Brauer and could be written down without computing; it only checks the brief's guess.
- No Lean.

## New relative to
- CRY-1992 / CRY-1996 / CRY-2010: the spin-orbit closure as Sym^(N-1) (traces kept) plus the harmonic's stretched top
  of N holons; the atom's closure as Pol_(<= n-1)(S^3).
- CRY-2008 / CRY-1888: the SO(4) trace of two chronon-pair roots placed on the raster: adjacency (bracket, difference
  channel) for perpendicular copies, two apart (sum channel) for identical copies; the harmonic never adjacent and
  never bracketed; no bracket at all between identical copies.
- CRY-1887 / CRY-1883: the clique bound set against the last closures under three countings; only the pixel count
  stops at 184, none at 126.
- run 2198: A(2m) = dim Sym^(2m-1)(R^4) is its osc(2m-1) = 2A(2m) restated (not new).
