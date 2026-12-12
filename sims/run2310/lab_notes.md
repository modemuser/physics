# Run 2310: the light state in the one label set
Asked (12 Dec): throw out the old labels; port everything in sequence. The light state of runs 2299-2301 (c^2 = 242/5, the
zero mode on the electron's copies 2 and 4, m = c (1 - u^2)) was found in the old labels: first in line.
Predicted: the electron's table in particles is 5 (e) x 10 (L, charge -1): five massive, five left-handed without a
partner; no zero mode of the day on both sides, so no first-order lift.
## Results (`scan.txt`, `scan2.txt`; test_membrane.test_zero_modes_in_the_one_label_set)
- Vacuum the neutral L, Lbar (Higgs-like, 20 roots):
  electron L(-1) -> e, 5 x 10: rank 5, masses 13.901 (x2), 10.618 (x2), 4.243: m^2 = 9 {17 + 2 sqrt5, 17 - 2 sqrt5, 2}, the
  ring's five modes (+-k pairs and k = 0); five L without a partner.
  up Q(2/3) -> u, 15 x 15: rank 15, per colour 16, 7.960 (x2), 4.317 (x2). down Q(-1/3) -> d, 30 x 15: rank 15.
  neutrino L(0) -> ring, 20 x 10: rank 10, 10.24 ... 1.84, 1.84, 1.76.
- The whole charge -1 lepton set (10 L + 5 e) as one square table: Higgs-like standing roots rank 10, ring roots rank 12, both
  rank 14. On every zero mode every carrier (2, 3, 5) is exactly zero: those states are massless at every depth.
- HELD: no zero mode of the day is lifted by the two-carrier in the one label set. The light state and its constant
  c^2 = 242/5 belonged to the old frame and are retired (membrane.LIGHT_MASS_C2 removed). The interval law
  m = c (1 - u^2) = 4 c alpha omega stays as a tool with c passed in (membrane.light_mass*, Observer.light_mass(c2)),
  for a state some carrier lifts at first order; none is known in the one set yet.
Built: membrane.zero_modes(days): rank, zero modes on each side, each carrier's singular values on them.
## What is new and next
- Massless at every depth: one charged lepton (both sets of standing roots), three (ring roots standing alone). Exactly massless states are a
  problem unless they are explained (no new particles).
- The ring's five modes give degenerate +-k pairs; the turning observer splits +-k (run 2295): next, the masses of the
  one label set under the observer's turn and the focus.
