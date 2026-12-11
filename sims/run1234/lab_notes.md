# Run 1234: a body falls through a horizon

(`movie.html`, built by `movie.py` from the saved frames).

**Searched first.** Bodies falling in fields outside (runs 1209 to 1230, within a few per cent of the law). Nothing on a body crossing a horizon. Tower: run 42 (infall of tokens), run 263 (a signal counted out to the horizon), run 189 (the still picture inside).

**Tested.** A field that stays as it is, u = RH/r, the horizon where u = 1; the clock (1 − u)/(1 + u), below nothing inside. A body whose turn is its mass times that clock; nothing else.
1. In space (`run.py`): eight links, box 80, horizon at 12, a packet of width 4 let go at rest at 24, turn 1.
2. On a line (`line.py`): horizon at 300, a packet of width 30 let go at rest at 600, turn 1.2.

**Predicted before** (for the run in space). (1) Speed climbs to the speed of light at the horizon. (2) Passes through, slows inside, comes to rest near the mirror point, radius 6. (3) Falls back out. (4) Squares kept, stays on its line. (5) Least sure: how much the packet is torn.

**Results, in space.** Squares kept (4e-16), on its line (1e-3): (4) held. The rest FAILED. The speed reached 0.59, not 1 (0.84, 0.68, 0.59 of the law's at ticks 10, 20, 30). The packet's width grew from 4 to 9 at the horizon and to 15. It did not turn at 6: it went through the middle to −9 on the far side by tick 92, and sloshed back and forth, 30 to 43% of it inside.

**Why (worked out after).** The phase a tick at the start is 1/3, so the body's wavelength near the horizon is about 19 places, more than the horizon's radius 12. It crosses as a wave, not as a body. My set-up; (5) was far too mild.

**One corrected go, on a line**, horizon 300 against a wavelength of 16 (19 wavelengths across). Same predictions.
| tick | middle | speed over the law's | share inside | written over squares |
|---|---|---|---|---|
| 0 | 600 | | 0 | +1.00 |
| 200 | 557 | 1.006 | 0 | +0.88 |
| 400 | 429 | 0.992 | 0.01 | +0.49 |
| 600 | 247 | 0.88 | 0.82 | −0.33 |
| 800 | 176 | (turning) | 0.98 | −0.78 |
| 1000 | 316 | 0.91 | 0.42 | +0.06 |
| 1200 | 479 | 0.91 | 0.00 | +0.67 |
| 1400 | 566 | (turning) | 0.00 | +0.92 |
The middle crosses the horizon at tick 560, turns at 171 at tick 760 (mirror point 150), crosses back out at tick 1000, climbs to 578 at tick 1500. Squares kept to 1e-14. (1), (2), (3) held here: to 1% outside, to about 10% near and behind the horizon, the turning point 14% out for a packet 38 to 54 wide. The second swing is smeared: width 70 to 150.

**Not predicted, and it corrects me.** "Written over squares" is the meeting of the amount going forward with the one going back. It falls from +1 through nothing at the horizon to −0.78 inside, and comes back. So a body that falls in changes branch at the horizon (it keeps its phase a tick, and with the clock backward that is the other branch): at the horizon it writes nothing (it is light there), and inside it writes with the other sign in our field. Earlier the same evening I had concluded in `MirrorBehindHorizon` that a body inside writes with the same sign; that holds only for a body sitting at rest inside. Header corrected; record WAL-089 corrected.

**Limits.** The field stays as it is; one line for the clean case; one size each; the still picture's field continued inside.

**Seventh scene (25 Nov, late).** Light falling at one body: three packets (phase a tick 0.3, 0.1, 0.01) on run 1249's profile and step, launched far out where the line is free. Total squares stay one; sent back is 0 until a packet has turned and ends within a tenth of a percent of all. The scene says on screen that the step with the ruler in it is put in (WAL-111). Slip: the first go launched at r = 260, where the line is already graded, so a part went outward at once and the read-out showed 10 to 16 percent sent back too early; mended.
