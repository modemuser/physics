# Run 2435: the link order, the synchronization between the clock of two and the four links

**Searched first.** CRY-NEW-227 (run 2434: alone, p and n part (-15, 15, -15, 15) a period, space-like; every
interaction of range one outrun); CRY-NEW-221's flag (every lone doublet drifts space-like over a period); config
`link_order` (put in, 't mod 4', listed as used by machine.world.World); tests/test_universe (over sixty ticks
c_j = (f - 15 sigma (-1)^j)/2: the clock of two's part piles on alternate links because link parity = tick parity).

**Why.** The bit of a chronon is the machine's; which of the four links tick t's bit is laid on is the modem's (the
off-diagonal block of the one matrix). With j = t mod 4 the even ticks always go to links 0, 2 and the odd to 1, 3:
the period-two part of the bit (the clock of two, sigma) adds up on alternate links and never cancels. A
synchronization put in, not forced.

**Counted first (orders.py; exact).** For every root, its displacement per link over one realignment of day and order:
- t mod 4 (realigns after 60): 114 space-like (L, Lbar, Q, Qbar, W, X), 100 time only (u, d, e and conjugates),
  26 at rest (gluons, ring).
- forward then mirror, 0 1 2 3 1 0 3 2 (realigns after 120, a year): 212 time only, 28 at rest (W, gluons, ring).
- shifted, (t + t // 4) mod 4 (realigns after 240): the same, 212 and 28.
No root moves in space under either balanced order; the 28 at rest are exactly the roots of the tick's three clocks.

**Next, predicted.** With the link order moved into the modem and set to forward-then-mirror: a lone QQQ proton, a
neutron, a positron stay at one point of space year after year (moving along time only); bodies sent together stay
together in space; two bodies sent apart in time-only motion keep their spatial distance; and in the link distance the
proton and neutron part along time only (their f differ? both Lbar: f equal: they stay together on the links too).

**Code.** The world sends bits only (TickFrame (id, bit), no link); the link a bit is laid on is the modem's,
`modem/links.py` (orders 't mod 4', 'forward then mirror', 'shifted'), read by `modem.places.Places(links=...)` and by
the screen in `modem.modem`. Default unchanged ('t mod 4'); config `link_order` now lists the modem as its user.

**Results, every order of period dividing 8 (all_orders.py, boost.py; all 4^8 = 65536 sequences; exact).** Over 120
ticks (8 is prime to 15, so each residue mod 8 sees the clocks of three and five whole and they cancel), a root's
displacement on link j is
    c_j = (f/8) N_j + (sigma-part) (E_j - O_j),
N_j the ticks of the eight laid on link j, E_j and O_j the even and odd ones among them.
- Parity-balanced orders (E_j = O_j on every link): 2716. In every one each root moves exactly (f/8) N: the same
  direction for all, a common boost (equal shares N = (2, 2, 2, 2): time only, 576 orders; one link: light, 4; the
  rest: bodies slower than light, 2136). No relative motion in space between any two lone roots; the 28 roots of the
  tick's clocks at rest.
- Parity-unbalanced orders (62820): every one has roots faster than light (82 to 114 of them). The W moves.
So: the clock of two (weak isospin) reaches space only through a link order that ties tick parity to links, and then
always faster than light. Nothing faster than light forces the parity-balanced orders; no link preferred forces equal
shares; together they force the rest frame in which lone roots move along time only. (Scoped: periods dividing 8.)

**Bodies (probe.py; two years; (link distance, space distance)).** 'forward then mirror' and 'shifted' agree:
- Lone proton, neutron, positron: (-6, -6, -6, -6); electron (6, 6, 6, 6): along time only, 0 in space.
- Deuteron one step apart (288): 72 merged into one place, 216 at (1, 1): together in space, with or without blocks
  (under t mod 4: 36 merged, 252 at 60 to 61 on the links, 120 in space).
- Two positrons (360): at (1, 1) or merged, as before.
- p pbar (48) and hydrogen (288), no blocks: 12 or 13 apart on the links, 1 in space: they part along TIME only, one
  forward, one back (f of opposite sign): held in space, drifting apart in time. With blocks frozen at (1, 1).
- Running back exact.

**Predictions.** Lone doublets along time only: held. Deuteron together in space: held (and on the links: f equal).
Not predicted: opposite charges part in time (a synchronization: their clocks run opposite ways), and
every order without faster-than-light freezes all relative motion in space of lone roots.

**Verdict.** The move of the link order into the modem is kept (architecture: the machine knows nothing of links).
The faster-than-light drift of runs 2428 to 2434 was the 't mod 4' order, a put-in; the default is not yet changed:
a balanced order leaves no relative motion in space for lone roots, so whatever moves bodies relative to each other
must come from meetings, not from the bits laid on links.
