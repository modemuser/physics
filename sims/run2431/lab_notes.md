# Run 2431: places as nested blocks (Tom's overlapping 2 x 2 squares; Margolus; blocks of blocks)

**Searched first.** registry find (Margolus block; block renormalization Kadanoff; 2x2 block): see the search output
in the chat; relatives: CRY-NEW-221 to 223 (places; nothing leaves; neighbour exchange thrown out: binding is sharing a
place). The year is a 2 x 2 block of half-days on the four links (tests/test_universe: each link gets one half of the
day over sixty ticks, the same half twice a year).

**The rule (modem.places, blocks='overlap' or 'tiling', level K; off by default).** A block of side 2^K on each of the
four links is a place: everything in one block moves together that tick by the summed bit of all its living chronons,
keeping its offsets. Level 0 is the point (as before). Put in: side 2, and (tiling) the alternation.
- overlap: places within 2^K - 1 steps on every link are one body (chained); bodies never leave.
- tiling: the level-K tiling at tick t is offset by o_K(t) = 2^(K-1) ((t >> (K-1)) mod 2) on every link (Margolus at
  K = 1, a binary counter above: zoom 2 in space = zoom 2 in time). What shares a tile this tick moves together.
Meetings stay at points (exactly two chronons at a point).

**Five cases (K = 1), predictions.**
1. A lone QQQ proton: undisturbed (one block). Both versions.
2. Two positrons one step apart: in one block they move together by 2g each (a place moves by its sum): they do NOT
   part in 'overlap' (failure expected); in 'tiling' they part when a tiling splits them, then drift alike (equal
   roots): stay near. Expected: no repulsion in either.
3. p and pbar one step apart: in one block their sum is 0: frozen, never at one point: no annihilation (failure).
4. p beside e (1440 cases): 'overlap' binds every pair that starts within a block (all one-step starts), at rest (p + e
   a ring root); 'tiling' binds a share, the rest leak.
5. Something carried off at capture: nothing (no mechanism).
**Zoom (K = 2).** Bodies of K = 1 as units: same shares at twice the distance and twice the time if self-similar.

**Results (probe.py; exact; the blocks kept as blocks.patch, not in the package).**
| | overlap K=1 | tiling K=1 | overlap K=2 | tiling K=2 |
|---|---|---|---|---|
| 1 lone proton, 5 years | (-90, 60, -90, 60), undisturbed | same | same | same |
| 2 e+ e+ (40), apart after a year | 1 in all (held together) | 0: 15, 1: 16, 2: 9 | 2 in all | 0 to 4 |
| 3 p pbar (288) | no event, frozen | no event | no event | no event |
| 4 p beside e (1440), two years | 1440 bound | 198 bound, 1242 parted | 1440 bound | 108 bound |
| 5 carried off | nothing | nothing | nothing | nothing |
Running back exact in all four.

Predictions 1, 3, 5 held; 2 held (no repulsion); 4 held for overlap (binds every one-step start), and tiling binds a
share (198 of 1440 at K = 1, 108 at K = 2).

**Verdict.** Thrown out as it stands: blocks bind without regard to what is bound. Overlap holds positrons together as
firmly as hydrogen and freezes p beside pbar; tiling binds a share of each. Moving together by the summed bit is
blind to the sign of what is bound (bits are linear): what is missing is a condition on the content, which a pair
holds and which it does not. The zoom test proper (level-1 bodies as the units of level 2) was not run; places as units
at K = 2 bind 108 against 198 at K = 1, so the shares are not the same at face value.
