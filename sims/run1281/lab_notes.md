# Run 1281: what is the mirror behind a horizon on four links (and eight)?

Probe, one round. Exact algebra (sympy) for the place's rule; walks on a line, the four-link net and the eight-link net with
run 1224's `netlib.Net.step_body` (the body's rule `MassOnNet.turned` at every place) and run 1228's `four(L)` net (diamond).
Lean beside it: `TopDown/Horizon/MirrorFourLinks.lean`.

## Searched first
- `registry.py find` "mirror four links conjugate", "time reversal antiunitary complex conjugate rule"; `seen.py` "mirror conjugate
  four links", "time reversal conjugate amounts". Found: WAL-160 (line: coin(−θ) = D·coin(θ)·D; four links "by hand no D, a trace
  argument, not in Lean"), WAL-088 (each turn at −θ is the conjugate of the turn at θ), WAL-087, WAL-089, WAL-090, WAL-091 (run 1234:
  the meeting falls to −0.78 inside), BOT-241, BOT-242, BOT-243, BOT-246 (the proposed four-link test), BOD-048 and
  Handedness.mirror_flips_hand (the other hand), BOT-110 (the dwell flip turns a step into its undoing; another line), MassLaw.body_and_mirror.
  No record states the mirror as complex conjugation of the state on a net, nor the time-reversal identity, nor what happens at a stretch's edges on a net.
- Code reused: sims/run1224/netlib.py (Net, step_body, packet, clock), sims/run1228/run.py (`four`, the diamond net), netlib `lattice` (eight links).

## Tested
A. Exact (sympy), the place's rule T(θ) = (2cosθ/q)·J − e^{iθ}·1 on q links (the amount sent back on each link; "link labels"), at
   the exact point e^{iθ} = (3+4i)/5 (a generic angle, cos θ = 3/5), q = 2, 3, 4, 6, 8: every matrix M with M·T(θ) = c·T(−θ)·M, for
   c = 1 and c = −1 (the dimension of that space; nothing invertible if it is 0); the eigenvalues of T(θ) and T(−θ) as sets with
   multiplicity, which decides any phase c. The same in "travel labels" P·T(θ) (P pairs each link with its opposite, q even), the
   labelling of WAL-160's coin on a line. Named candidates: diagonal signs, the swap in pairs, 1 − (2/q)J.
B. Walks (complex double precision; no chance in the model). Field u = RH/r, clock N = (1 − u)/(1 + u), the stretch S = the places with
   u > 1. Three runs from the same real packet at rest outside: MIRROR (θ = m·N, below nothing inside: the rule of run 1234, which is the
   mirrored rule behind the horizon, WAL-088), BARE PLAIN (θ = m·|N|), EDGE-CONJ PLAIN (θ = m·|N|, and every amount that crosses the
   stretch's edge in a tick is conjugated). Per link and tick: densities. Per place: the written amount w = (2/q)|sum of arrivals|² − sum of
   |arrivals|² (WAL-085's time wire squared less the space wires'; on a line 2·Re(ā·b), the meeting), and an Im kind
   I = sum over pairs of arriving links e < e' of Im(conj f_e · f_e'). Line (ring of 1801, RH 300, start 600, width 30, m 1.2, 1200 ticks),
   four links (diamond box 48, RH 10, start 18, width 3, m 1, 60 ticks), eight links (box 40, same field and packet, 60 ticks).
C. On a small four-link net (box 16) with a turn field set at random by me (fixed seed 7, the experimenter's setting, not chance in the
   model): conj∘U(θ)∘conj = U(−θ); U(θ)ᴴ = R·U(−θ)·R with R the reversal of every link (the amount on x→y put on y→x); U unitary; and space
   inversion Π (x → (1,1,1) − x, which swaps the two kinds of place) with Π·U(θ)·Π = U(θ∘Π).

## Predicted before
(The lead's guesses F1 to F5; mine below, written before any run.)
1. (F1) In link labels there is no M at all, diagonal or not, with M·T(θ) = T(−θ)·M, for every q including 2 (trace: q·e^{iθ} − 2cosθ is
   not real). With a minus (c = −1) only q = 2 has solutions (the line's D). For q ≥ 3 no phase c works at a generic angle (the
   eigenvalue e^{−iθ} once and −e^{iθ} q − 1 times cannot be matched). In travel labels q = 2 has D (WAL-160) and q = 4, 6, 8 have none.
2. (F2) MIRROR and EDGE-CONJ PLAIN have the same density at every link and tick to rounding (1e-13), on all three nets; w is the same at every place.
   I is the same outside the stretch and of the opposite sign inside.
3. (F3) MIRROR against BARE PLAIN: densities close (under 1% of the peak on the line; on the nets I guess under 5%), but w inside of the
   opposite sign: on the line MIRROR's w inside goes below nothing (−0.78-like, WAL-091) and BARE PLAIN's stays above. So on four links
   the written amount is of the Re kind and the mirror, compared with the run that conjugates at the edges, does not change it; compared
   with the bare plain run it flips. "The opposite meeting inside" (WAL-160) is a statement relative to which plain run, not about the mirror alone.
4. (F4) C: conj∘U∘conj = U(−θ) and Uᴴ = R·U(−θ)·R to 1e-15: the mirrored rule is the plain rule run backward with every link reversed.
   Π·U(θ)·Π = U(θ∘Π): parity keeps the rule; so the horizon's mirror is not the other hand as an operation, though both flip the hand angle of a phase pattern (F5, by hand).
Least sure: 3 on the nets (the 3D packet is torn, run 1234 part 1).

## Results
All in `log.txt`, `results.json`; spectra check in `spec.py`. Computed unless said.

**A, exact (sympy over Q(i), e^{iθ} = (3+4i)/5).** Dimension of {M : M·T(θ) = c·T(−θ)·M} and the largest rank found in it:
| q | link labels, c = 1 | link labels, c = −1 | travel labels P·T, c = 1 | D = diag(1,−1,..) in travel labels |
|---|---|---|---|---|
| 2 | 0 | 2, rank 2 (invertible: D) | 2, rank 2 | works |
| 3 | 0 | 4, rank 2 (none invertible) | (q odd) | |
| 4 | 0 | 6, rank 2 | 4, rank 2 | fails |
| 6 | 0 | 10, rank 2 | 6, rank 2 | fails |
| 8 | 0 | 14, rank 2 | 8, rank 2 | fails |
At this angle no phase c makes the eigenvalues match for q ≥ 3; for q = 2 only c = −1. By hand (the table is normal) a phase exists for q ≥ 3 exactly when e^{4iθ} = 1: at θ = π/2 the rule is −i times one and c = −1 works, at θ = π it is real and c = 1 works (second reader, five angles). 1 − (2/q)J and the swap in pairs fail for every q. Trace difference
T(−θ) − T(θ) = 2i·q·sin θ (symbolic). (Rank 2 is a lower bound from one fixed combination of the null vectors; by hand it is the most,
since only one eigenvalue on each side has a partner.)

**B, walks.** MIRROR against EDGE-CONJ PLAIN: densities, written w, and the Im kind (opposite inside) agree EXACTLY (0.0, bit for bit,
since conjugation is exact in floating point), on the line, four links and eight links. Prediction 2 HELD. This checks bookkeeping, not two rules: the edge-conjugated run is the mirrored run relabelled by Kd (iterate_mirror).
MIRROR against BARE PLAIN:
- line: densities to 0.6% of the peak; w inside: mirror −0.785, bare +0.785 at tick 800 (equal and opposite to 4 figures at every
  tick); the Im kind also opposite. Prediction 3 HELD on the line.
- four links: densities differ by up to 0.99 of the peak (ticks 30 to 60). w inside: mirror goes to −0.25 and stays below nothing;
  bare stays between −0.01 and +0.08. Prediction 3 FAILED on four links: the mirror is not close to the bare plain rule there. The
  mirror still writes with the other sign inside (below nothing), the bare rule does not.
- eight links: the same as four links (density difference up to 0.999 of the peak; w inside mirror −0.22, bare −0.01 to +0.08).
Squares kept to 12 figures in every run.

**C, four links box 16, random turn field (seed 7) and a uniform turn 0.7.** conj∘U(θ)∘conj = U(−θ): 0.0. U unitary to 2e-16.
Uᴴ = R·U(−θ)·R: 0.0. Parity Π·U(θ)·Π = U(θ∘Π): 0.0; Π·U·Π against U(−θ): 2.0 (not the mirror). Spectra of U(θ) and U(−θ), best
one-to-one matching: largest gap 1.29 (uniform), 1.11 (random), the same with a minus; trace of U² is the conjugate, not equal
(uniform: −550.44 ± 1009.10i). So on the four-link net there is NO linear map at all, even spread over the whole net, taking the plain
rule to the mirrored one, not even for a uniform turn: the many repeated eigenvalues of U sit at ±e^{iθ} (513 each on this net), those of
the mirror at ±e^{−iθ}. Only the one band that obeys the law z + 1/z = 2cos θ·C is shared. Prediction 4 HELD (the spectra part was not predicted). Uᴴ = R·U(−θ)·R is true by hand from the entries on any net (second reader), so R followed by conjugation is a time reversal of the plain rule. The spectra match at a uniform turn of π/2 (second reader): the 'no linear map' is for the angles tried.

## Slips
- First go ran 40 minutes in sympy (symbolic eigenvalues and 128 sign tables at q = 8); killed and redone with the eigenvalues in closed
  form (checked on eigenvectors) and exact null spaces over Q(i). No numbers changed between the two goes for q = 2, 3, 4.
- Sorting complex eigenvalues to compare spectra can misalign; redone with an optimal matching (same verdict). The matched gaps (1.29, 1.11) come from spec.py, whose output is not saved; log.txt and results.json still hold the sorted gaps (1.29, 2.0).

## Limits
One field (u = RH/r, held still), one packet each, short runs on the nets (60 ticks, horizon 10, a body torn as in run 1234 part 1).
The written amount used is WAL-085's place formula, carried by hand from real amounts (2·total² − 4·sum of squares, WrittenOnWires) to complex ones as (2/q)|sum|² − sum of |·|²; whether it is what the machine writes, and whether a written amount below nothing inside is a taking back in our count (WAL-089), is not shown. The Im kind is one chosen pattern
(pairs in index order), a stand-in for any Im(conj a·b) quantity.

## What it is and is not
It is: on any net the mirror behind a horizon acts on the state as complex conjugation inside the horizon with one more conjugation on
links that cross it (Lean, MirrorFourLinks); on a line that conjugation can be replaced by a linear sign flip (WAL-160) and the mirror is
then almost the bare plain rule; on four and eight links it cannot: no linear relabelling at one place, and none over the whole net at the angles tried. On a net with no edge the mirror is the plain rule relabelled by conjugation (same densities from a real start); the difference in density, and the writing below nothing inside, come through the horizon's edge.
It is not: a statement about what the machine's horizon is, or that the written amount is a reading.
