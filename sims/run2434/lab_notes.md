# Run 2434: the body-level seesaw (two places in one block hand their difference across)

**Searched first.** CRY-NEW-226 (run 2433: chronon-level swap inside blocks changes nothing; what crosses: a ring root
between like charges, the W between p and n); CRY-NEW-225 (blocks held by the bond's sum face); the colour seesaw runs
by itself (colour goes round a QQQ proton's triangle each tick, run 2427's checks). Checked before: the one-wave roots
of the tick's three clocks are exactly W+- (clock of two, 2 roots), the gluons (three, 6) and the ring (five, 20);
every like-charge crossing is a ring root (clock of five), p - n is the W (clock of two).

**The rule (modem.places seesaw='any' or 'clock', with blocks='overlap', level 1; machine.world.seesaw; bus
NearFrame).** After a tick's moves and meetings, two live places within one block are handed to the machine; if the
difference of their summed roots r = S_P - S_Q is a root ('clock': one of the 28 roots of the tick's clocks), and one
chronon a of P has <a, r> = 1 and one b of Q has <b, r> = -1 (choose the pair with the lowest ids when there are
several), the machine sets a -> a - r, b -> b + r: the two places trade their sums (a seesaw; next tick r turns to -r).
A place rocks at most once a tick. Undone exactly.

**Predictions.** The link the tick takes is t mod 4, so a seesaw rocking every tick gives P the proton's bits on the
even links and the neutron's on the odd: over a period their relative step is -15/2 (sigma_p - sigma_n) (1, 1, 1, 1),
along time only. So:
1. Deuteron: rocks every tick while in the block; the link distance grows (along time), the distance in space stays
   bounded. Measured both ways.
2. Two positrons: rock on the ring root (both variants): the same (relative step along time only, held in space).
   If so, like charges are held in space too: a failure for repulsion.
3. p pbar: S_P - S_Q = 2p, not a root: no seesaw; frozen as before.
4. Hydrogen: p - e not a root on ring slots (<p, e> = -1): no seesaw; held as before.

**Results (probe.py; exact; the seesaw kept as seesaw.patch, not in the package).** Overlap, K = 1, two years.
- Deuteron (288): rocks in 216 cases, never every tick; 36 held as without, 252 parted, 115 to 120 apart in space
  (120 without). Traced: the seesaw rocks while the pair is in the block (four ticks running in 108 cases), and every
  pair has left the block by tick 6 (36 each at ticks 1 to 4 and 6, 108 at tick 5).
- Two positrons (360): within 10 on the links and 5 in space with or without (they move alike); rocking in 228.
- p pbar (48) and hydrogen on ring slots (288): no rocking (the differences are not roots); unchanged.
- 'any' and 'clock' give the same numbers (every crossing here is a clock root). Running back exact.
Why the deuteron cannot be held by anything of range one: alone, p moves (-9, 6, -9, 6) a period and n (6, -9, 6, -9)
(sigma +1 and -1); their relative step (-15, 15, -15, 15) is purely spatial, sum c^2 - (sum c)^2 = 900 > 0: they part
faster than light. CRY-NEW-221's flag (every lone doublet drifts space-like over a period) is what defeats every
interaction of range one tried (runs 2430, 2433, 2434).

**Predictions.** 1 FAILED (space not bounded: the pair leaves the block before a period); 2 held trivially (positrons
move alike); 3, 4 held.

**Verdict.** Thrown out. Next is not another connection: a lone nucleon's motion is space-like; that motion, not the
binding, is what to look at.
