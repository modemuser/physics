# Lab Notes — E5 `TheFallerCrossesNothing`

- **Ran after 7 Dec stop/update:** Yes (`[two-rule comparison]`).
- **Searched first:** Same Part E searches (`CRY-113`, `CRY-445`, `CRY-1311`, `CRY-1366`).
- **Tested & Predicted:**
  - Finite tick budget `B = 100` (`Q[j] = round(B * omega(x_j))`, `alpha[j] = (B - Q[j])/B`), giving last active place `j_last` where `alpha > 0` (`x_last = 8.50` vs continuum `M/2 = 8.00` for `M = 16.0`, `N_last = 0.0309`, `D_last = 129`).
  - Predicted: falling packet stalls/bounces at `j_last` with zero inside; falling detector in `|0_flat>` sees nothing unusual before `j_last` and a massive excitation spike if bounced off `j_last`.
- **Results:**
  - Packet (`m = 0.15`, `x_0 = 32.0`): falls smoothly `32.00 -> 15.34` (`t = 1200`, `74.83%` within `10` sites of `x_last`), then bounces cleanly outward `15.34 -> 21.80` (`t = 1800`).
  - Detector (`L = 280`, `H_queue`, `|k| <= 0.60`, `sig_tau = 26`): `BeforeWall` (`s = 80 -> 17.8`) sees `W_up = 6.32e-4 -> 1.63e-5` (`r = 2.01e-4 -> 6.42e-6`, empty); `WallBounce` (`v = +-0.8` reversing at `x = 2.0`) sees `W_up = 2.607 -> 0.232` (`r = 4.250 -> 0.532`, `> 4000x` spike!).
- **Slips & Limits:** `B = 100` makes `x_last = 8.50` sit outside `M/2 = 8.00`; no dynamic back-reaction or absorption/marking at `j_last` is modelled (elastic wall reflection).
