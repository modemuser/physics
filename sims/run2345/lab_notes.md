# run2345: the nuclear force's carriers and their masses, from the roots and the tick

## Question
CRY-NEW-112/113 gave every sign of the nuclear force from the nucleon roots, with one coupling along nucleon number:
V(r) = g^2 (e^{-m_v r} - (3/4) e^{-m_s r}) / r. Left open: which exchange carries each part, and its mass (m_v/m_s),
and the overall scale. The atom's lesson: there the force was given and we only solved; here the force is the open
question. This run asks the structure for the carriers' masses before any binding is computed.

## Searched first
- `registry.py find`: pion (7 records: MAT-109, MAT-139 Goldstone count with the lock put in; CRY-1931, CRY-1938
  quark-antiquark sums; CRY-1953 the hostile correction: no meson identification is made, the changer is the W root);
  meson rho omega, sigma scalar meson, Yukawa range exchange mass, quark bound pair meson: 0 records.
- nucleus binding deuteron; nucleon decay halflife beta magic: CRY-1869 (binding formula, PAIR and UNIT fitted),
  CRY-1868/1898/1905 (closures and forms on E8), CRY-1993/2012 (the walk's well: r_v in [0.80, 0.85] gives the
  closures; the ratio scanned, then candidates from the modem's shares, none forced), runs 2206-2217 (shell sums with
  pairing, all fits, guides).
- `seen.py` nuclear force exchange / half-life decay table / binding energy chart: 0 lines.
- New here: a mass for an exchanged quantum read from the tick, not put in.

## The reading tested (stated before computing)
The tick W (order 30) splits the eight directions into the steady part ker(W - 1) (rank 1, the day vector b) and the
carriers d = 2, 3, 5 (ranks 1, 2, 4) (physics.modem.modulation). On carrier d the tick turns each plane by 2 pi k/d,
k prime to d. A quantum that lives on carrier d therefore turns by a fixed phase per tick: read as its mass angle,
theta = 2 pi k / d (d = 2: pi; d = 3: 2 pi/3; d = 5: 2 pi/5 and 4 pi/5 on its two planes; steady: 0, massless).
This is a reading (mass = phase per tick at rest, as for the walk), not derived.

## Predictions (before computing)
P1. H, the sum of the five places (the direction nucleon number is read along), is fixed by the tick (the tick moves
    the ring place a -> a + 1), so H lies on the steady line: H = k b. Then nucleon number on a nucleon root is a
    multiple of f = -6Y. Consequence: the vector along nucleon number is MASSLESS in this reading, a long-range
    repulsion, which cannot be the nuclear force's omega. Predicted as a failure of the simplest reading.
P2. The changer c (the kind exchange, the W root) has period 2 (the tick swaps weak isospin): it lies on the
    two-carrier alone, mass angle pi.
P3. The 20 movers h_j - h_k (keep the kind, change the slot) lie on the five-carrier only (period 5), mass angles
    2 pi/5 and 4 pi/5, with brightness split between the two planes by the ring step |j - k| (1 or 2).
P4. The rank-2 (scalar) exchange along nucleon number, H (x) H, is steady too: massless, as P1.
P5. Whatever comes out, the ratio m_v/m_s inside the bulk window m_v/m_s > 2/sqrt3 = 1.155 and near the walk's
    shell window [1.25, 1.29] would be a hit; I expect no reading here to land there (probability ~ 20%).

## Not done here
No binding is computed. No fit. The overall scale (MeV) is not asked: the framework's MeV needs m_p, put in.

## Results (out.txt; exact unless said)
- P1 HIT, and with it the predicted failure. H = -b exactly (<H,H> = 30, W H = H). Nucleon number b(r) = <r,H>/3 =
  -f(r)/3 = 2Y on all 240 roots (212 with f != 0 at ratio -1/3, the 28 with f = 0 at 0). The "nucleon number" reading
  of CRY-NEW-112 is the steady line, hypercharge's: in the phase-per-tick reading its rank-1 (vector) and rank-2
  (scalar) exchanges are massless, long range. They cannot be the short-range omega and sigma. Their pair sums
  A(A - 1)/2 stand; their range does not.
- P2 HIT. The changer c (and -c, the two kind-changing passing roots) has W c = -c: all brightness on the two-carrier
  (2 of 2), period 2, phase pi per tick.
- P3 HIT. All 20 movers (the kind-keeping passing roots) lie on the five-carrier alone (2 of 2), period 5. Over the
  two planes (2 pi/5 and 4 pi/5 per tick) they split 1 - 1/sqrt5 : 1 + 1/sqrt5 (10 movers) or the reverse (10):
  the same 1 +- 1/sqrt5 as the icosian images' squared radii (CRY-NEW-125). A place h_k splits 6/5 steady, 4/5 five.
- P4 HIT (follows from P1).
- P5 no vector/scalar ratio: both are massless here. A count match, as a LEAD only: the phase of the changer over the
  movers' two phases is pi/(4 pi/5) = 5/4 and pi/(2 pi/5) = 5/2; 5/4 lies just under the walk's shell window
  [1.252, 1.291] and above the bulk threshold 2/sqrt3. Which carrier is vector and which scalar is NOT given here,
  and how a phase per tick maps to a Yukawa mass (theta, 2 sin(theta/2), ...) is not settled: with 2 sin(theta/2)
  the ratios are 1.05 and 1.70.

## Reading
What passes between two nucleon roots (a - b a root) is massive in this reading: 20 movers at 2 pi/5 and 4 pi/5 a tick,
2 changers at pi. What the earlier record used as the force's carrier (the reading along nucleon number) is the steady
line and massless. So the short-range force must be carried by the movers and the changer; the steady line carries a
long-range part that is hypercharge's. Next: the pair potential from mover and changer exchange (rank, sign, which
reading couples), then the deuteron.

## Slips, limits
- The mass reading (phase per tick of the carrier a quantum lives on) is put in. Standard tick order only.
- No binding computed; no scale; nothing fitted.

## Check 3 (after the run, asked by the comparison with the 8 Dec balance; exact, not predicted beforehand)
Brightness (steady, 2, 3, 5) by the package's names: each modem part hosts one family of carriers whole:
W (2 roots) 0, 2, 0, 0; gluons (6) 0, 0, 2, 0; ring = the movers (20) 0, 0, 0, 2; the steady line is hypercharge's.
Matter is spread: L and Lbar (the nucleon and lepton roots) 3/10, 1/2, 0, 6/5; e, e^c 6/5, 0, 0, 4/5;
Q 1/30, 1/2, 2/3, 4/5; u, u^c 8/15, 0, 2/3, 4/5; d, d^c 2/15, 0, 2/3, 6/5; X 5/6, 1/2, 2/3, 0.
So colour's carriers live wholly on the period-3 carrier and join no two nucleon roots (CRY-1927); what passes between
nucleon roots is colourless (movers on 5, the changer on 2). The 8 Dec scratch balance (the older deck plan, kept privately):
the charge part spreads freely (pushes), the part along the neutrino's bits is taken in at every second pixel (holds),
one half a pixel put in. Here the same split appears from the tick: steady = spreads, carriers = turn and stay near.
Ported 13 Dec: the logic now lives in physics.matter.nucleon_force.mover_classes, five_carrier_plane_split, nucleon_number_against_f (tests in tests/test_nucleon_force.py).
