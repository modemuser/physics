# Run 2809: a root's thirty bits as a polynomial, and the leptons' masses

**Searched first.** `registry.py find bits polynomial generating delay shifted generation`, `find thirty bits
pattern tick later generations place cycle shift`: CRY-1760 (the bits as a polynomial in lambda), CRY-1761 (its
ratio as a mass rule: 0 of 4040), CRY-1724 (overlap of left and right by lag), CRY-1170 (no number of the tower
matches the ratios beyond chance), CRY-1468 (day sums of the copies), readout: g_t(w a) = g_(t+1)(a).

**Tested, and why.** Mass as two things at once, a halving (the size of z) and a smooth part (its angle): the
charged leptons' masses from their left and right patterns at one z.

**Predicted before running** (in chat): right-handed patterns are delays, so steps are equal and one z on them
cannot give 207 and 17; left and right together might. Result: they do not either.

**Results.**
- e, mu, tau right: `00+0000+...`, `0+0000+...`, `+0000+...`. Left: e `0+-00+00-+` x 3, mu `00000+-+-+` x 3,
  tau `-+00000+-+` and on. Meetings of left and right: tau 0, 10, 20; e 2, 12, 22; mu 6, 16, 26.
- At the machine's z, nearest: 'right' at 1/2: 2 and 2 against 206.77 and 16.82.
- Guide (scratch scan, z free): right: best 50, 50; left and left times right: 66, 1.9; left plus right: 0.9,
  1.6; meeting: 0.15, 16.8. Nothing within a factor of ten on both.

**What it means.** A single weight per tick turns delays into equal steps. The measured steps are unequal (7.69 and
4.07 halvings). So mass is not one polynomial at one z on these patterns.

**Lead.** First meetings at ticks 0, 2, 6: steps of two and four ticks, ratio 2 (measured 1.89), with electron and
muon the wrong way round. At a quarter a tick that would be 16 and 256 against 16.8 and 207. Not a fit; not chased.

**Slips.** The first scan looked the patterns up on every call and did not finish in two minutes; stopped and rerun
with the patterns kept.

**Limits.** Five rules only. Reading A's order of the generations on the ring is a put-in.

**Added the same day: the ladder against Koide (scratch, by hand and in digits; a guide).** Square roots of the
masses 1 : y : y^3 (steps of one and two units). Koide's Q = 2/3 fixes y = 0.24657: tau/muon 16.45 (measured 16.82),
muon/electron 270.6 (measured 206.77). With y = 1/4, a halving of the amplitude a tick: Q = 0.6635, ratios 16 and
256. With y from the measured tau/muon: Q = 0.6692, muon/electron 282.8. So the ladder has Koide's value to half a
per cent at y = 1/4 and misses muon/electron by a quarter: the measured steps are in ratio 1.889, not 2. Equal steps
give 22.96 and 22.96. Brannen's form with 2/9 radian gives 206.770 and 16.818. By hand: Q = <a^2>/(3 <a>^2), so
Q = 2/3 is <a^2> = 2 <a>^2, the spread equal to the mean; for a bit carried on a share p of ticks <a^2>/<a>^2 = 1/p,
so it is p = 1/2, and the read-out's mean square bit over the 240 roots and thirty ticks is 1/2.
