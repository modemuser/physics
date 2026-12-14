# Run 2432: blocks held by E8's bond

**Searched first.** CRY-NEW-224 (run 2431: blocks as places bind without regard to content); CRY-NEW-223 (exchange
between neighbours does not bind); CRY-973 (the fuse meeting: <a, b> = -1, the sum a root of one wave). Checked
before building: p + e is a root (the ring) for 6 of the 10 electron slots against K0; e+ + e+ and e- + e- never (0 of
100 slot pairs each); p + pbar = 0; two of the three pairs of a QQQ proton's quarks add to a root, one is orthogonal;
p + n is not a root.

**The rule (modem.places with blocks, level K, run 2431's patch; plus a bond from the machine).** Units start as the
places; at each level k = 1 .. K the units sharing a level-k block (overlap: within 2^k - 1 steps, chained; tiling:
the tile of the unit's first place) are handed to the machine (a BondFrame: each unit's chronon ids; no root crosses),
which answers which pairs are bonded: the two units' summed roots add to a root or to zero. Bonded units, chained,
become one unit of level k. The top units move together that tick by their summed bit. Meetings stay at points.

**Six cases, predictions (K = 1 and 2, both versions).**
1. A lone proton: undisturbed.
2. Two positrons nearby: never bonded: they move apart or alongside as without blocks (no binding).
3. p and pbar nearby: bonded (sum zero), move together with bit 0: frozen side by side, no annihilation (no rule
   annihilates a whole body): a failure, expected.
4. p beside e: bound in 6 of 10 slots (the ring), overlap; tiling a share of those; the other 4 slots part.
5. Something carried off: nothing.
6. Deuteron (p beside n): not bonded at either level (p + n not a root): parts. A failure, expected.

**Results (probe.py; tests/modem/test_places.py; exact).** "Bound": never beyond one block (2^K - 1 steps) in two years.
| | overlap K=1 | tiling K=1 | overlap K=2 | tiling K=2 |
|---|---|---|---|---|
| 1 lone proton | undisturbed | undisturbed | undisturbed | undisturbed |
| 2 e+ e+ (40), apart after a year | 0: 7, 1: 33 | 0: 7, 1: 33 | 2: 40 | 2: 40 |
| 3 p pbar (288) | bonded, frozen 1 apart, no event | parted 34 to 36 | frozen 2 apart | mostly parted |
| 4 p + e, ring slots (864) | 864 bound | 108 bound | 864 bound | 72 bound |
| 4 p + e, other slots (576) | 180 near, 396 parted | 36 near | 162 near, 414 parted | 36 near |
| 6 deuteron (288) | 36 near, 252 parted | 36 near | 288 parted | 288 parted |
Slot K0 itself is bonded by sum zero (the electron there is the proton root's opposite): its 8 starts in the test
are held, frozen; with them out, no unbonded pair stays within a block at K = 1, and 1 of 24 at K = 2.

**Predictions.** 1 held. 2 held (never bonded; no repulsion either). 3 held (bonded, frozen, no annihilation: a
failure as expected). 4 held for overlap, exactly: every ring pair bound at both levels; tiling breaks bonds at its
shifts (108 and 72 of 864). 5: nothing carried off (none built). 6 held (deuteron not bonded; parts).

**Verdict.** Kept, overlap version (blocks='overlap', off by default): blocks held by E8's bond bind hydrogen by
content and the same at level 2 twice as far apart (the zoom holds for hydrogen). The tiling version loses its bonds
at each shift. Open: like charges are not repelled; a whole body with sum zero does not annihilate; the deuteron and
so nuclei are not bonded by the sum; nothing is carried off at capture.
