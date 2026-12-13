# Run 2418: the observer's durations, apart from the machine's

**Searched first.** CRY-NEW-213, CRY-NEW-214 (sixty ticks, the 15), CRY-1829 (a root's bits by carrier), machine.tick's
names (tick, hour 10, day 30, year 120 with the year read as 'one frame on each link' in the four-frame window).

**Why.** The 60 and the 15 of run 2416 come from space-time counting in fours while the machine counts in days. The
machine's durations (tick, hour, day, year) are E8's; the four links are E12's. So the observer has its own
durations, and they, not the machine's, decide which of the machine's clocks show in space.

**Built.** `spacetime/durations.py` (space-time's own, no machine import): LINKS = 4 (E12's null links), STEP = 1,
FOUR = 4, and period(day) = lcm(day, 4), link_share(day), shared(day) = gcd(day, 4), link_ticks, for a day handed in.
`modem/durations.py` (where the machine's day meets the links): DAY = 30 passed on, SHARED = 2, PERIOD = 60,
LINK_SHARE = 15; `per_link` (exact, Fractions), `clocks_seen`.
`Universe.numbers()` split by side ('machine', 'space-time'). The year's comment in machine.tick now on the machine's
side (a day in each of the four frames of the turn of four on E8).

**Prediction.** Only windows that are whole periods cancel the clocks of three and five on every link.

**Results (tests/spacetime/test_durations.py, exact).**
1. A step, a four, fifteen ticks, an hour and a machine day all show every clock (1, 2, 3, 5) on some link.
2. A period (from any start) and a year show only the steady clock and the clock of two.
3. Over a period, for all 240 roots: c_j = LINK_SHARE (f / DAY - (sigma/2)(-1)^j); the steady carrier gives
   LINK_SHARE f / DAY on every link (time), the carrier of two -LINK_SHARE (sigma/2)(-1)^j (direction).
4. In a period link j holds the 15 ticks of parity j of the day; in a machine day the links hold 8, 8, 7, 7.
Prediction met.

**Reading.** The day and the links share only the factor 2, so the clock of two (the weak clock) is the one machine
clock the observer's space keeps as direction; the steady part is its time; the hour's clocks (three, five) show only
inside a period, as short-time jitter. A machine day is not an observer's duration.

**Slips.** The first version put everything in spacetime/durations.py, importing the machine's day; the existing
test that space-time takes its tick only through the modem failed on it. Split as above.

**Limits.** The energy levels computed so far (atoms/, the seesaw and plate runs) used machine durations (day, year);
recomputing them in the observer's (four, period) is not done. Link order put in.
