# Run 1316: predicted before (saved before the first run)

Tested: the map's own body (walk A' = shift+1 of (cA - i s B), B' = shift-1 of (-i s A + c B), c = cos th, s = sin th;
cos E = cos th cos k), as a packet of mean momentum k drifting at v = dE/dk. Which of its own per-net-tick
quantities carries the root sqrt(1 - v^2), against 1, 1 - v, 1 - v^2?

The brief's predictions: (P1) 2 sqrt(f b) is sqrt(1 - v^2) only at long wavelength and some trigonometric
expression in general; (P2) E - k v carries the root at long wavelength; (P3) the flipping rate does too if a
bounce is the meeting of the two parts.

Mine (differ in places):
- M1. 2 sqrt(f b) is sqrt(1 - v^2) EXACTLY at every k, theta, because f + b = 1 and f - b = v (WAL-136, proven).
  By hand: 1 - v^2 = sin^2 th / sin^2 E, so 2 sqrt(f b) = sin th / sin E exactly. P1 should fail on "only long wavelength".
- M2. E - k v: carries the root only at long wavelength (miss grows with th and k, as the reader's 0.2765 vs 0.3029 at
  m = 0.5, k = 0.8). At th = 0.05 within 1e-3.
- M3. The share that turns per net tick is s^2 (f + b) = sin^2 th, the same at every v: NO slowing in net ticks
  (the coin turns by th a tick whatever the drift). P3 as "turns per net tick" should fail. The slowing, if any, is in the coherent sum.
- M4. The meeting 2 Re(conj A B)/(|A|^2+|B|^2) is <= 2 sqrt(f b) = root, with equality only if A, B are in phase.
  Guess: it follows the root at small k, th and falls short elsewhere. Ratio to rest not 1 - v or 1 - v^2.
- M5. Of the four tested lines the root fits only the exact 2 sqrt(f b); no turning rate per net tick fits 1 - v or 1 - v^2.
